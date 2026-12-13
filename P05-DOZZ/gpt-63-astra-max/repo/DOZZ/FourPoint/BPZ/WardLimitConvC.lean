/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WeakConvGMC

public section

section

/-! # Uniform bounds for the symmetrized kernels

With a Lipschitz test function `φ` supported where `ρ = 1` (with margin `2δ`), the antisymmetrized
kernel built from any kernel `L` with `|L(w)| ≤ c|v|/|w|` is bounded by a multiple of
`ρ(x)|k(x)| ρ(y)|k(y)|`, uniformly in the cutoff: near the diagonal the combination
`φ(x)ρ(y) − φ(y)ρ(x)` is `φ(x) − φ(y)`, of size `Lip(φ)|x − y|`, which cancels the kernel
singularity. The far-region test function is bounded by a multiple of `ρ(x)|k(x)|` times the
far mass. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- A continuous compactly supported real function is uniformly continuous. -/
theorem bpz_unifCont_of_compact {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x', ‖x - x'‖ ≤ δ → |f x - f x'| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hf)
    ε hε
  refine ⟨δ / 2, by positivity, fun x x' hxx' => ?_⟩
  have := h (show dist x x' < δ by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

namespace BPZLimitData

variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}

theorem phi_cont (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : Continuous φ := by
  obtain ⟨L, hL⟩ := hd.φ_lip
  exact hL.continuous

theorem phi_bdd (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |φ x| ≤ B := by
  obtain ⟨B, hB⟩ := hd.phi_cont.bounded_above_of_compact_support hd.φ_compact
  exact ⟨max B 0, le_max_right _ _, fun x => by
    bound⟩

theorem abs_phi_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (x : ℂ) : |φ x| ≤ B * ρ x := by
  by_cases hx : φ x = 0
  · rw [hx, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hB x)) (hd.ρ_nonneg x)
  · rw [hd.rho_eq_one (subset_tsupport φ hx), mul_one]
    exact hB x

/-- The antisymmetrized kernel is bounded by `ρ|k| ⊗ ρ|k|`, uniformly in the kernel `L`. -/
theorem abs_symKer_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {Lφ : ℝ≥0} (hLφ : LipschitzWith Lφ φ) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ}
    (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖) (x y : ℂ) :
    |bpzSymKer φ ρ k L x y| ≤
      c * ‖v‖ * (Lφ + B / δ) * ((ρ x * |k x|) * (ρ y * |k y|)) := by
  have hδ := hd.δ_pos
  have hB0 := (abs_nonneg _).trans (hB 0)
  have hρx := hd.ρ_nonneg x
  have hρy := hd.ρ_nonneg y
  have hP : 0 ≤ (ρ x * |k x|) * (ρ y * |k y|) := by positivity
  have hC : 0 ≤ c * ‖v‖ * (Lφ + B / δ) := by positivity
  unfold bpzSymKer
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, zero_mul, zero_div, abs_zero]
    positivity
  have hxy' := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [abs_div, abs_two, abs_mul, abs_mul, abs_mul]
  by_cases hnear : ‖x - y‖ < 2 * δ
  · rw [hd.near_diag hnear]
    by_cases hφe : φ x = φ y
    · rw [hφe, sub_self, abs_zero, zero_mul, zero_mul, zero_div]
      positivity
    have hρ1 : ρ x = 1 ∧ ρ y = 1 := by
      have hor : φ x ≠ 0 ∨ φ y ≠ 0 := by
        by_contra h
        push Not at h
        exact hφe (by simp [h.1, h.2])
      rcases hor with h | h
      · have hxt := subset_tsupport φ h
        refine ⟨hd.rho_eq_one hxt, ?_⟩
        by_contra hne
        have := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hne)
        linarith
      · have hyt := subset_tsupport φ h
        refine ⟨?_, hd.rho_eq_one hyt⟩
        by_contra hne
        have := hd.sep y hyt x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
        rw [norm_sub_rev] at this
        linarith
    rw [hρ1.1, hρ1.2]
    have hlip : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
      rw [← Real.dist_eq, ← dist_eq_norm]; exact hLφ.dist_le_mul x y
    have hLb := hL (x - y)
    trans (Lφ * ‖x - y‖) * (|k x| * |k y|) * (c * ‖v‖ / ‖x - y‖) / 2
    · gcongr
    refine le_of_eq_of_le (b := c * ‖v‖ * Lφ / 2 * (|k x| * |k y|)) ?_ ?_
    · field_simp
    rw [one_mul, one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : Lφ / 2 ≤ Lφ + B / δ := by
      have := Lφ.coe_nonneg; have : 0 ≤ B / δ := by positivity
      linarith
    calc c * ‖v‖ * Lφ / 2 = c * ‖v‖ * (Lφ / 2) := by ring
      _ ≤ c * ‖v‖ * (Lφ + B / δ) := mul_le_mul_of_nonneg_left this (by positivity)
  · push Not at hnear
    have h1 : |φ x * ρ y - φ y * ρ x| ≤ 2 * B * (ρ x * ρ y) := by
      have ha := hd.abs_phi_le hB x
      have hb := hd.abs_phi_le hB y
      trans |φ x| * ρ y + |φ y| * ρ x
      · refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hρy, abs_of_nonneg hρx]
      refine le_of_le_of_eq (b := B * ρ x * ρ y + B * ρ y * ρ x) ?_ ?_
      · gcongr
      ring
    have hLb : |L (x - y)| ≤ c * ‖v‖ / (2 * δ) :=
      (hL (x - y)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hnear)
    trans 2 * B * (ρ x * ρ y) * (|k x| * |k y|) * (c * ‖v‖ / (2 * δ)) / 2
    · gcongr
    refine le_of_eq_of_le (b := c * ‖v‖ * (B / δ) / 2 * ((ρ x * |k x|) * (ρ y * |k y|))) ?_ ?_
    · field_simp
    apply mul_le_mul_of_nonneg_right _ hP
    have : B / δ / 2 ≤ Lφ + B / δ := by
      have := Lφ.coe_nonneg; have : 0 ≤ B / δ := by positivity
      linarith
    calc c * ‖v‖ * (B / δ) / 2 = c * ‖v‖ * (B / δ / 2) := by ring
      _ ≤ c * ‖v‖ * (Lφ + B / δ) := mul_le_mul_of_nonneg_left this (by positivity)

/-- The far-region test function is bounded by `ρ|k|` times the far mass. -/
theorem abs_mixTest_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ} (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖)
    {m : Measure ℂ} (hint : Integrable (fun y => (1 - ρ y) * k₂ y) m) (x : ℂ) :
    |bpzMixTest φ ρ k k₂ L m x| ≤
      c * ‖v‖ / (2 * δ) * B * (ρ x * |k x|) * ∫ y, (1 - ρ y) * k₂ y ∂m := by
  have hδ := hd.δ_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold bpzMixTest
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun y => ?_)
  have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  have hR0 : 0 ≤ c * ‖v‖ / (2 * δ) * B * (ρ x * |k x|) * ((1 - ρ y) * k₂ y) := by
    have := hd.ρ_nonneg x
    positivity
  by_cases hφx : φ x = 0
  · rw [hφx]
    simpa using hR0
  by_cases hρy : ρ y = 1
  · simp [hρy]
  have hLb :=
    (hL (x - y)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (hd.sep x (subset_tsupport φ hφx) y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)))
  have hφ' := hd.abs_phi_le hB x
  have hBρ : 0 ≤ B * ρ x * |k x| := mul_nonneg (mul_nonneg hB0 (hd.ρ_nonneg x)) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  refine le_of_le_of_eq (b := (1 - ρ y) * k₂ y * (B * ρ x * |k x| * (c * ‖v‖ / (2 * δ)))) ?_ ?_
  · gcongr
  ring

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # Limits of the single integrals of the cutoff Ward identity

Along integer cutoffs, the cutoff part `∫ ρ k₁ dM_n` of the mixed mass converges in probability to
`∫ ρ k dM`, and the left integral `∫ ∂_v(φ k̃) |x|₊⁴ e^{γ² q h_n} dM_n` converges to
`∫ ∂_v(φ k̃) |x|₊^{4+γ²q} dM`, where `k = k̃ |x|₊^{4+γ²q}`. Both follow from the convergence of
random test functions, since the pinned weights converge uniformly on the cutoff region. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_hasCompactSupport_of_ball {f : ℂ → ℝ} {R : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hf x (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx)

namespace BPZLimitData

theorem rho_k₂_cont (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : Continuous fun y => ρ y * k₂ y := by
  have h : (fun y => ρ y * k₂ y) = fun y => (ρ y * kt y) * normPlus y ^ (4 + γ ^ 2 * q) := by
    funext y; rw [hd.k₂_eq]; ring
  exact h ▸ hd.ρkt_cont.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
    (bpz_normPlus_pos x).ne')

theorem rho_zero_of_norm (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, R < ‖y‖ → ρ y = 0 := by
  obtain ⟨R, hR⟩ := hd.ρ_bdd
  exact ⟨max R 0, le_max_right _ _, fun y hy => hR y (lt_of_le_of_lt (le_max_left _ _) hy)⟩

theorem phi_zero_of_rho_zero (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {x : ℂ} (hx : ρ x = 0) :
    φ x = 0 := by
  by_contra h
  rw [hd.rho_eq_one (subset_tsupport φ h)] at hx
  exact one_ne_zero hx

theorem measurable_cutWeight (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (r : ℝ) :
    Measurable (bpzWardCutWeight γ q r kt) := by
  exact (hd.kt_meas.mul (bpz_measurable_normPlus.pow_const _)).mul
    (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))

/-- The cutoff part of the mixed mass converges. -/
theorem conv_cut (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ y, ρ y * bpzWardCutWeight γ q n kt y ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ y, ρ y * k₂ y ∂M ω) := by
  have : IsProbabilityMeasure P := hp.hX.1
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  have hV : 0 < K + 1 := by linarith
  have hk₂b : ∀ y, |ρ y * k₂ y| ≤ K + 1 := by
    intro y
    by_cases hy : ρ y = 0
    · rw [hy, zero_mul, abs_zero]; exact hV.le
    · have h2 := (hK 0 le_rfl y hy).2
      rw [← hd.k₂_eq] at h2
      rw [abs_of_nonneg (mul_nonneg (hd.ρ_nonneg y) (hd.k₂_nonneg y))]
      refine le_trans (mul_le_mul (hd.ρ_le_one y) h2 (hd.k₂_nonneg y) zero_le_one) ?_
      linarith
  have hk₁b : ∀ (n : ℕ) y, |ρ y * bpzWardCutWeight γ q n kt y| ≤ K + 1 := by
    intro n y
    by_cases hy : ρ y = 0
    · rw [hy, zero_mul, abs_zero]; exact hV.le
    · have hw0 : 0 ≤ bpzWardCutWeight γ q n kt y := by
        unfold bpzWardCutWeight
        have := hd.kt_nonneg y
        have := Real.rpow_nonneg (bpz_normPlus_pos y).le 4
        positivity
      rw [abs_of_nonneg (mul_nonneg (hd.ρ_nonneg y) hw0)]
      refine le_trans (mul_le_mul (hd.ρ_le_one y) (hK n (Nat.cast_nonneg n) y hy).1 hw0 zero_le_one) ?_
      linarith
  refine (bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc).tendstoInMeasure_random_test (fun n _ y => ρ y * bpzWardCutWeight γ q n kt y)
    (fun _ y => ρ y * k₂ y)
    (fun n => (hd.ρ_meas.comp measurable_snd).mul ((hd.measurable_cutWeight n).comp measurable_snd))
    ((hd.ρ_meas.comp measurable_snd).mul (hd.k₂_meas.comp measurable_snd)) hR0
    (V := fun _ => K + 1) measurable_const (fun _ => hV.le)
    (fun n => Eventually.of_forall fun _ y => hk₁b n y)
    (Eventually.of_forall fun _ y => hk₂b y)
    (fun n _ y hy => by grind)
    (fun _ y hy => by grind) ?_ ?_
  · intro ε hε
    obtain ⟨δ', hδ', h⟩ := bpz_unifCont_of_compact hd.rho_k₂_cont
      (bpz_hasCompactSupport_of_ball (R := R) fun y hy => by grind)
      (ε * (K + 1)) (by positivity)
    exact ⟨δ', hδ', Eventually.of_forall fun _ x x' hxx' => h x x' hxx'⟩
  · intro ε hε
    filter_upwards [hd.cutWeight_tendsto (ε * (K + 1)) (by positivity)] with n hn
    refine Eventually.of_forall fun _ y => ?_
    by_cases hy : ρ y = 0
    · rw [hy, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
    · have h := hn y hy
      rw [← hd.k₂_eq] at h
      rw [← mul_sub, abs_mul, abs_of_nonneg (hd.ρ_nonneg y)]
      refine le_of_le_of_eq (mul_le_mul (hd.ρ_le_one y) h (abs_nonneg _) zero_le_one) ?_
      exact one_mul _

end BPZLimitData

theorem bpz_fderiv_mul_zero_of_notMem {φ kt : ℂ → ℝ} (v : ℂ) {x : ℂ}
    (hx : x ∉ tsupport φ) : fderiv ℝ (fun x => φ x * kt x) x v = 0 := by
  have : fderiv ℝ (fun x => φ x * kt x) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx ((tsupport_fderiv_subset ℝ).trans
      (tsupport_mul_subset_left (f := φ)) h)
  rw [this, zero_apply]

namespace BPZLimitData

theorem continuous_fderiv_apply (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    Continuous fun x => fderiv ℝ (fun x => φ x * kt x) x v :=
  (hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The left integral converges. -/
theorem conv_left (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω) := by
  have : IsProbabilityMeasure P := hp.hX.1
  have hμ := bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  set f' : ℂ → ℝ := fun x => fderiv ℝ (fun x => φ x * kt x) x v with hf'
  have hf'c : Continuous f' := hd.continuous_fderiv_apply v
  obtain ⟨Rφ, hRφ⟩ := hd.φ_compact.isCompact.isBounded.exists_norm_le
  set R : ℝ := max Rφ 0 with hRdef
  have hf's : ∀ x, R < ‖x‖ → f' x = 0 := fun x hx => bpz_fderiv_mul_zero_of_notMem v (fun h =>
    by have := (hRφ x h).trans (le_max_left Rφ 0); linarith)
  obtain ⟨B₁, hB₁⟩ := hf'c.bounded_above_of_compact_support (bpz_hasCompactSupport_of_ball hf's)
  set A : ℝ := max B₁ 0 / c * K with hA
  have hA0 : 0 ≤ A := by positivity
  have hV : 0 < A + 1 := by linarith
  -- the relation with the cutoff weights on the support of `φ`
  have hrel : ∀ (r : ℝ) x, x ∈ tsupport φ →
      bpzWardLeftWeight γ q r kt φ v x = f' x / kt x * bpzWardCutWeight γ q r kt x := by
    intro r x hx
    have hkt := (lt_of_lt_of_le hc (hck x hx)).ne'
    unfold bpzWardLeftWeight bpzWardCutWeight
    simp only [hf']
    field_simp
  have hrel₀ : ∀ x, x ∈ tsupport φ →
      f' x * normPlus x ^ (4 + γ ^ 2 * q) = f' x / kt x * (kt x * normPlus x ^ (4 + γ ^ 2 * q)) := by
    intro x hx
    have hkt := (lt_of_lt_of_le hc (hck x hx)).ne'
    field_simp
  have hratio : ∀ x, x ∈ tsupport φ → |f' x / kt x| ≤ max B₁ 0 / c := by
    intro x hx
    have hkt := lt_of_lt_of_le hc (hck x hx)
    rw [abs_div, abs_of_pos hkt, div_le_div_iff₀ hkt hc]
    have h1 := LE.le.trans (hB₁ x) (le_max_left B₁ 0)
    exact le_trans (mul_le_mul_of_nonneg_right h1 hc.le) (mul_le_mul_of_nonneg_left (hck x hx) (le_max_right _ _))
  have hwb : ∀ (n : ℕ) x, |bpzWardLeftWeight γ q n kt φ v x| ≤ A + 1 := by
    intro n x
    by_cases hx : x ∈ tsupport φ
    · rw [hrel n x hx, abs_mul]
      have hρ1 := hd.rho_eq_one hx ▸ one_ne_zero
      have hw0 : 0 ≤ bpzWardCutWeight γ q n kt x := by
        unfold bpzWardCutWeight
        have := hd.kt_nonneg x
        have := Real.rpow_nonneg (bpz_normPlus_pos x).le 4
        positivity
      rw [abs_of_nonneg hw0]
      refine le_trans (mul_le_mul (hratio x hx) (hK n (Nat.cast_nonneg n) x hρ1).1 hw0 (by positivity)) ?_
      linarith
    · unfold bpzWardLeftWeight
      rw [bpz_fderiv_mul_zero_of_notMem v hx]
      grind
  have hg₀b : ∀ x, |f' x * normPlus x ^ (4 + γ ^ 2 * q)| ≤ A + 1 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [hrel₀ x hx, abs_mul]
      have hρ1 := hd.rho_eq_one hx ▸ one_ne_zero
      have hw0 : 0 ≤ kt x * normPlus x ^ (4 + γ ^ 2 * q) :=
        mul_nonneg (hd.kt_nonneg x) (Real.rpow_nonneg (bpz_normPlus_pos x).le _)
      rw [abs_of_nonneg hw0]
      refine le_trans (mul_le_mul (hratio x hx) (hK 0 le_rfl x hρ1).2 hw0 (by positivity)) ?_
      linarith
    · rw [show f' x = 0 from bpz_fderiv_mul_zero_of_notMem v hx, zero_mul, abs_zero]
      exact hV.le
  have hg₀c : Continuous fun x => f' x * normPlus x ^ (4 + γ ^ 2 * q) :=
    hf'c.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl (bpz_normPlus_pos x).ne')
  have hwm : ∀ n : ℕ, Measurable (bpzWardLeftWeight γ q n kt φ v) := by
    intro n
    exact (hf'c.measurable.mul (bpz_measurable_normPlus.pow_const _)).mul
      (Real.measurable_exp.comp ((continuous_bpzPin _).measurable.const_mul _))
  refine hμ.tendstoInMeasure_random_test (fun n _ x => bpzWardLeftWeight γ q n kt φ v x)
    (fun _ x => f' x * normPlus x ^ (4 + γ ^ 2 * q))
    (fun n => (hwm n).comp measurable_snd) (hg₀c.measurable.comp measurable_snd) (le_max_right _ _)
    (V := fun _ => A + 1) measurable_const (fun _ => hV.le)
    (fun n => Eventually.of_forall fun _ x => hwb n x)
    (Eventually.of_forall fun _ x => hg₀b x)
    (fun n _ x hx => by
      unfold bpzWardLeftWeight
      rw [show fderiv ℝ (fun x => φ x * kt x) x v = 0 from hf's x hx]
      simp)
    (fun _ x hx => by grind) ?_ ?_
  · intro ε hε
    obtain ⟨δ', hδ', h⟩ := bpz_unifCont_of_compact hg₀c
      (bpz_hasCompactSupport_of_ball (R := R) fun x hx => by
        grind)
      (ε * (A + 1)) (by positivity)
    exact ⟨δ', hδ', Eventually.of_forall fun _ x x' hxx' => h x x' hxx'⟩
  · intro ε hε
    have hεc : 0 < ε * (A + 1) / (max B₁ 0 / c + 1) := by positivity
    filter_upwards [hd.cutWeight_tendsto _ hεc] with n hn
    refine Eventually.of_forall fun _ x => ?_
    by_cases hx : x ∈ tsupport φ
    · rw [hrel n x hx, hrel₀ x hx, ← mul_sub, abs_mul]
      have h1 := hratio x hx
      have h2 := hn x (hd.rho_eq_one hx ▸ one_ne_zero)
      refine le_of_le_of_eq (b := (max B₁ 0 / c + 1) * (ε * (A + 1) / (max B₁ 0 / c + 1))) ?_ ?_
      · exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
      field_simp
    · simp only [bpzWardLeftWeight, hf', bpz_fderiv_mul_zero_of_notMem v hx, zero_mul, sub_zero, abs_zero]
      positivity

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # Limits of the double integrals of the cutoff Ward identity

The double integral of the antisymmetrized cutoff kernel against the cutoff chaos converges in
probability to that of the limit kernel `(φ(x)ρ(y) − φ(y)ρ(x)) k(x) k(y) K_v(x − y)/2` against the
limit chaos: the kernels are bounded uniformly, coincide with the limit kernel away from the
diagonal up to the uniformly convergent pinned weights, and the limit chaos has no atoms. The
far-region test functions converge as random test functions. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_abs_mul_sub_mul_le {p p' u u' A B : ℝ} (hp : |p'| ≤ A) (hu : |u| ≤ B) :
    |p * u - p' * u'| ≤ |p - p'| * B + A * |u - u'| := by
  have : p * u - p' * u' = (p - p') * u + p' * (u - u') := by ring
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; gcongr
  · rw [abs_mul]; gcongr

theorem bpz_frac_mul_le_one {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V) :
    S * V / ((S + 1) * (V + 1)) ≤ 1 := by
  bound

/-- The antisymmetrized limit kernel is uniformly continuous in the first variable away from
the diagonal. -/
theorem bpz_antisym_kern_cont {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) (v : ℂ) :
    ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x' y, η ≤ ‖x - y‖ →
      ‖x - x'‖ ≤ δ → |(a x * b y - a y * b x) / 2 * bpzKern v (x - y) -
        (a x' * b y - a y * b x') / 2 * bpzKern v (x' - y)| ≤ ε := by
  intro η hη ε hε
  obtain ⟨Ba, hBa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Bb, hBb⟩ := hb.bounded_above_of_compact_support hbc
  set A : ℝ := max Ba 0 with hA
  set B : ℝ := max Bb 0 with hB
  have hA0 : 0 ≤ A := le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAx : ∀ x, |a x| ≤ A := fun x => by
    bound
  have hBx : ∀ x, |b x| ≤ B := fun x => by
    bound
  set V : ℝ := ‖v‖ with hVdef
  have hV0 := norm_nonneg v
  set e₀ : ℝ := ε * η / ((A + B + 1) * (V + 1)) with he₀
  have he₀p : 0 < e₀ := by positivity
  obtain ⟨δa, hδa, hua⟩ := bpz_unifCont_of_compact ha hac e₀ he₀p
  obtain ⟨δb, hδb, hub⟩ := bpz_unifCont_of_compact hb hbc e₀ he₀p
  set δk : ℝ := ε * (η / 2) ^ 2 / (6 * ((A * B + 1) * (V + 1))) with hδk
  have hδkp : 0 < δk := by positivity
  refine ⟨min (min δa δb) (min (η / 2) δk), by positivity, fun x x' y hxy hxx' => ?_⟩
  have h1 := hxx'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hxx'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hxx'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hxx'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη2 : 0 < η / 2 := by positivity
  have hx'y : η / 2 ≤ ‖x' - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x x' y
    linarith
  have hxy2 : η / 2 ≤ ‖x - y‖ := by linarith
  have hPb : |(a x' * b y - a y * b x') / 2| ≤ A * B := by
    rw [abs_div, abs_two]
    have e1 := mul_le_mul (hAx x') (hBx y) (abs_nonneg _) hA0
    have e2 := mul_le_mul (hAx y) (hBx x') (abs_nonneg _) hA0
    have : |a x' * b y - a y * b x'| ≤ 2 * (A * B) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul (a y) (b x')]
      linarith
    linarith
  have hKd : |bpzKern v (x - y) - bpzKern v (x' - y)| ≤ 3 * V * ‖x - x'‖ / (η / 2) ^ 2 := by
    have := abs_bpzKern_sub_le v hη2 hxy2 hx'y
    rwa [show x - y - (x' - y) = x - x' by ring] at this
  have hfirst : e₀ * (A + B) / 2 * (V / η) ≤ ε / 2 := by
    have := bpz_frac_mul_le_one (add_nonneg hA0 hB0) hV0
    have hrw : e₀ * (A + B) / 2 * (V / η) = ε / 2 * ((A + B) * V / ((A + B + 1) * (V + 1))) := by
      rw [he₀]; field_simp
    exact hrw ▸ le_of_le_of_eq (mul_le_mul_of_nonneg_left this (by positivity)) (mul_one _)
  have hsecond : A * B * (3 * V * δk / (η / 2) ^ 2) ≤ ε / 2 := by
    have := bpz_frac_mul_le_one (mul_nonneg hA0 hB0) hV0
    have hrw : A * B * (3 * V * δk / (η / 2) ^ 2) =
        ε / 2 * (A * B * V / ((A * B + 1) * (V + 1))) := by
      rw [hδk]; field_simp; ring
    exact hrw ▸ le_of_le_of_eq (mul_le_mul_of_nonneg_left this (by positivity)) (mul_one _)
  refine le_trans (bpz_abs_mul_sub_mul_le hPb ((abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) hη hxy))) ?_
  refine le_of_le_of_eq (b := ε / 2 + ε / 2) ?_ ?_
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (mul_le_mul_of_nonneg_left (hKd.trans (by gcongr)) (mul_nonneg hA0 hB0))) (add_le_add hfirst hsecond)
    have : (a x * b y - a y * b x) / 2 - (a x' * b y - a y * b x') / 2 =
        ((a x - a x') * b y - a y * (b x - b x')) / 2 := by ring
    rw [this, abs_div, abs_two]
    have e1 : |(a x - a x') * b y| ≤ e₀ * B := by
      simpa using mul_le_mul (hua x x' h1) (hBx y) (abs_nonneg _) he₀p.le
    have e2 : |a y * (b x - b x')| ≤ A * e₀ := by
      simpa using mul_le_mul (hAx y) (hub x x' h2) (abs_nonneg _) hA0
    have := (abs_sub _ _).trans (add_le_add e1 e2)
    linarith
  ring

namespace BPZLimitData

theorem rho_abs_cutWeight_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {K : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∀ y, ρ y ≠ 0 →
      bpzWardCutWeight γ q r kt y ≤ K ∧ kt y * normPlus y ^ (4 + γ ^ 2 * q) ≤ K)
    (hK0 : 0 ≤ K) (n : ℕ) (y : ℂ) :
    ρ y * |bpzWardCutWeight γ q n kt y| ≤ K ∧ ρ y * |k₂ y| ≤ K := by
  by_cases hy : ρ y = 0
  · rw [hy, zero_mul, zero_mul]; exact ⟨hK0, hK0⟩
  have hw0 : 0 ≤ bpzWardCutWeight γ q n kt y := by
    unfold bpzWardCutWeight
    have := hd.kt_nonneg y
    have := Real.rpow_nonneg (bpz_normPlus_pos y).le 4
    positivity
  obtain ⟨h1, h2⟩ := hK n (Nat.cast_nonneg n) y hy
  rw [← hd.k₂_eq] at h2
  rw [abs_of_nonneg hw0, abs_of_nonneg (hd.k₂_nonneg y)]
  exact ⟨(mul_le_mul (hd.ρ_le_one y) h1 hw0 zero_le_one).trans (by linarith),
    (mul_le_mul (hd.ρ_le_one y) h2 (hd.k₂_nonneg y) zero_le_one).trans (by linarith)⟩

theorem symKer_eq_zero (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → ρ y = 0) (k L : ℂ → ℝ) {x y : ℂ} (h : R < ‖x‖ ∨ R < ‖y‖) :
    bpzSymKer φ ρ k L x y = 0 := by
  unfold bpzSymKer
  rcases h with h | h
  · rw [hR x h, hd.phi_zero_of_rho_zero (hR x h)]; ring
  · rw [hR y h, hd.phi_zero_of_rho_zero (hR y h)]; ring

theorem symKer_eq_antisym (k L : ℂ → ℝ) (x y : ℂ) :
    bpzSymKer φ ρ k L x y = ((φ x * k x) * (ρ y * k y) - (φ y * k y) * (ρ x * k x)) / 2 * L (x - y) := by
  unfold bpzSymKer; ring

/-- The cutoff kernels converge uniformly away from the diagonal. -/
theorem symKer_unif (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y, η ≤ ‖x - y‖ →
      |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (bpzLamDeriv n · v) x y -
        bpzSymKer φ ρ k₂ (bpzKern v) x y| ≤ ε := by
  intro η hη ε hε
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  set V : ℝ := ‖v‖ with hVdef
  have hV0 := norm_nonneg v
  set ε' : ℝ := ε * η / (2 * ((B + 1) * (K + 1) * (V + 1))) with hε'
  have htail : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-n) < η := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      2).eventually (gt_mem_nhds (show 2 * 0 < η by linarith))
    simpa [Function.comp_def] using this
  filter_upwards [hd.cutWeight_tendsto ε' (by positivity), htail] with n hn htn x y hxy
  conv_lhs => rhs; equals (φ x * ρ y - φ y * ρ x) * (bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y -
    k₂ x * k₂ y) * bpzKern v (x - y) / 2 =>
    unfold bpzSymKer
    beta_reduce
    rw [show bpzLamDeriv n (x - y) v = bpzKern v (x - y) by
        rw [bpzLamDeriv_eq_of_far n (lt_of_lt_of_le htn hxy), smul_apply, bpzSoft_innerSL_apply, smul_eq_mul, bpzKern]
        ring]
    ring
  by_cases hρ0 : ρ x = 0 ∨ ρ y = 0
  · rcases hρ0 with h | h
    · simp [h, hd.phi_zero_of_rho_zero h]; positivity
    · simp [h, hd.phi_zero_of_rho_zero h]; positivity
  push Not at hρ0
  obtain ⟨hx0, hy0⟩ := hρ0
  have hdx := hn x hx0
  have hdy := hn y hy0
  rw [← hd.k₂_eq] at hdx hdy
  have hk2y := (hK n (Nat.cast_nonneg n) y hy0).2
  rw [← hd.k₂_eq] at hk2y
  have hprod : |bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y - k₂ x * k₂ y| ≤
      2 * (K * ε') := by
    have : bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y - k₂ x * k₂ y =
        bpzWardCutWeight γ q n kt x * (bpzWardCutWeight γ q n kt y - k₂ y) +
          k₂ y * (bpzWardCutWeight γ q n kt x - k₂ x) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by
      unfold bpzWardCutWeight
      have := hd.kt_nonneg x
      have := Real.rpow_nonneg (bpz_normPlus_pos x).le 4
      positivity), abs_of_nonneg (hd.k₂_nonneg y)]
    have e1 := mul_le_mul (hK n (Nat.cast_nonneg n) x hx0).1 hdy (abs_nonneg _) hK0
    have e2 := mul_le_mul hk2y hdx (abs_nonneg _) hK0
    linarith
  have hφρ : |φ x * ρ y - φ y * ρ x| ≤ 2 * B := by
    have e1 : |φ x * ρ y| ≤ B := by
      rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg y)]
      exact (mul_le_mul (hB x) (hd.ρ_le_one y) (hd.ρ_nonneg y) hB0).trans (by linarith)
    have e2 : |φ y * ρ x| ≤ B := by
      rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
      exact (mul_le_mul (hB y) (hd.ρ_le_one x) (hd.ρ_nonneg x) hB0).trans (by linarith)
    have := (abs_sub _ _).trans (add_le_add e1 e2)
    linarith
  have hKb :=
    (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) hη hxy)
  rw [abs_div, abs_two, abs_mul, abs_mul]
  refine le_trans ?_ (by
    have : B * K * (‖v‖) / ((B + 1) * (K + 1) * ((‖v‖) + 1)) ≤ 1 := by bound
    have hrw : 2 * B * (2 * (K * ε')) * (V / η) / 2 =
        ε * (B * K * V / ((B + 1) * (K + 1) * (V + 1))) := by
      rw [hε']; field_simp
    exact hrw ▸ le_of_le_of_eq (mul_le_mul_of_nonneg_left this hε.le) (mul_one _))
  gcongr

/-- The symmetric double integrals converge. -/
theorem conv_sym (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt)
        (fun w => bpzLamDeriv n w v) x y ∂bpzCutChaos P Xc γ n ω ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂M ω ∂M ω) := by
  have : IsProbabilityMeasure P := hp.hX.1
  have hμ := bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc
  have hatom := gmc_noAtoms_ae P X hp.hX γ hd.γ_pos hp.γ2 M hp.hM hp.hMm
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  set Cs : ℝ := 2 * ‖v‖ * (Lφ + B / δ) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hLn : ∀ (n : ℕ) w, |bpzLamDeriv n w v| ≤ 2 * ‖v‖ / ‖w‖ := fun n w =>
    abs_bpzLamDeriv_apply_le n w v
  have hbd₀ : ∀ x y, |bpzSymKer φ ρ k₂ (bpzKern v) x y| ≤ Cs * (K * K) := by
    intro x y
    refine (hd.abs_symKer_le hB hLφ zero_le_two v (fun w =>
      (abs_bpzKern_le v w).trans (div_le_div_of_nonneg_right (by linarith [norm_nonneg v])
        (norm_nonneg w))) x y).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hd.rho_abs_cutWeight_le hK hK0 0 x).2
      (hd.rho_abs_cutWeight_le hK hK0 0 y).2 (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0)
      hCs0
  have hac : Continuous fun x => φ x * k₂ x := by
    have h : (fun x => φ x * k₂ x) = fun x => (φ x * kt x) * normPlus x ^ (4 + γ ^ 2 * q) := by
      funext x; rw [hd.k₂_eq]; ring
    exact h ▸ hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
      (bpz_normPlus_pos x).ne')
  refine hμ.tendstoInMeasure_double hatom
    (fun n => bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (bpzLamDeriv n · v))
    (bpzSymKer φ ρ k₂ (bpzKern v))
    (fun n => measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas
      (hd.measurable_cutWeight n) ((fun n =>
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n)) n))
    (measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas hd.k₂_meas (measurable_bpzKern v))
    hR0 ?_ hbd₀ (fun n x y => hd.symKer_eq_zero hR _ _)
    (fun x y => hd.symKer_eq_zero hR _ _) ?_ (hd.symKer_unif v)
  · intro n x y
    refine (hd.abs_symKer_le hB hLφ zero_le_two v (hLn n) x y).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hd.rho_abs_cutWeight_le hK hK0 n x).1
      (hd.rho_abs_cutWeight_le hK hK0 n y).1 (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0)
      hCs0
  intro η hη ε hε
  obtain ⟨δ', hδ', h⟩ := bpz_antisym_kern_cont hac (bpz_hasCompactSupport_of_ball
    fun x hx => by rw [hd.phi_zero_of_rho_zero (hR x hx), zero_mul]) hd.rho_k₂_cont (bpz_hasCompactSupport_of_ball (R := R)
    fun x hx => by grind) v η hη ε hε
  refine ⟨δ', hδ', fun x x' y hxy hxx' => ?_⟩
  rw [symKer_eq_antisym, symKer_eq_antisym]
  exact h x x' y hxy hxx'

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # Limit of the far-region term of the cutoff Ward identity

The far-region test function `x ↦ ∫ (1 − ρ(y)) k₂(y) φ(x) k₁(x) T_n'(x − y)v dM(y)` only sees
pairs at distance at least `2δ`, where the truncated kernel is the limit kernel once the cutoff is
fine enough. It is therefore a random test function, equicontinuous with modulus proportional to the
far mass `∫ (1 − ρ) k₂ dM`, converging uniformly at the same scale; its integrals against the
cutoff chaos converge in probability. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- A kernel weighted by a function vanishing near the singularity is Lipschitz-continuous in
the first variable, with constants depending on the separation. -/
theorem bpz_weighted_kern_sub_le {a : ℂ → ℝ} {Ba η : ℝ} (hη : 0 < η)
    (hBa : ∀ z, |a z| ≤ Ba) (v y : ℂ) (hsep : ∀ z, a z ≠ 0 → η ≤ ‖z - y‖) (x x' : ℂ) :
    |a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)| ≤
      |a x - a x'| * (‖v‖ / η) + Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by
  have hBa0 := (abs_nonneg _).trans (hBa 0)
  have hK : ∀ z, η ≤ ‖z - y‖ → |bpzKern v (z - y)| ≤ ‖v‖ / η := fun z hz =>
    (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) hη hz)
  by_cases hx : a x = 0
  · by_cases hx' : a x' = 0
    · conv_lhs => rhs; rw [hx, hx']; ring
      rw [abs_zero]; positivity
    · have hL : |a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)| =
          |a x - a x'| * |bpzKern v (x' - y)| := by
        have e2 : a x - a x' = -a x' := by rw [hx]; ring
        conv_lhs => rhs; equals -(a x' * bpzKern v (x' - y)) => rw [hx]; ring
        rw [e2, abs_neg, abs_neg, abs_mul]
      rw [hL]
      have := mul_le_mul_of_nonneg_left (hK x' (hsep x' hx')) (abs_nonneg (a x - a x'))
      have h2 : 0 ≤ Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by positivity
      linarith
  · by_cases hx' : a x' = 0
    · conv_lhs => equals |a x - a x'| * |bpzKern v (x - y)| =>
        have e2 : a x - a x' = a x := by rw [hx']; ring
        conv_lhs => arg 1; equals a x * bpzKern v (x - y) => rw [hx']; ring
        rw [e2, abs_mul]
      have := mul_le_mul_of_nonneg_left (hK x (hsep x hx)) (abs_nonneg (a x - a x'))
      have h2 : 0 ≤ Ba * (3 * ‖v‖ * ‖x - x'‖ / η ^ 2) := by positivity
      linarith
    · have hxy := hsep x hx
      have hx'y := hsep x' hx'
      exact (bpz_abs_mul_sub_mul_le (hBa x') (hK x hxy)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
          have := abs_bpzKern_sub_le v hη hxy hx'y
          rwa [show x - y - (x' - y) = x - x' by ring] at this) hBa0))

namespace BPZLimitData

/-- The far-region integrand is dominated by the far weight. -/
theorem abs_mixIntegrand_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ}
    (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖) {Kk : ℝ} (hk : ∀ x, ρ x * |k x| ≤ Kk) (x y : ℂ) :
    |(1 - ρ y) * k₂ y * (φ x * k x * L (x - y))| ≤
      c * ‖v‖ / (2 * δ) * B * Kk * ((1 - ρ y) * k₂ y) := by
  have hδ := hd.δ_pos
  have hB0 := (abs_nonneg _).trans (hB 0)
  have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  have hKk : 0 ≤ Kk := (mul_nonneg (hd.ρ_nonneg x) (abs_nonneg _)).trans (hk x)
  have hR0 : 0 ≤ c * ‖v‖ / (2 * δ) * B * Kk * ((1 - ρ y) * k₂ y) := by positivity
  rw [abs_mul, abs_of_nonneg hw]
  by_cases hφx : φ x = 0
  · rw [hφx]; simpa using hR0
  by_cases hρy : ρ y = 1
  · simp [hρy]
  have hxt := subset_tsupport φ hφx
  have hsep := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)
  have hLb :=
    (hL (x - y)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsep)
  have hρx := hd.rho_eq_one hxt
  have hkx : |k x| ≤ Kk := by have := hk x; rwa [hρx, one_mul] at this
  have hφb := hB x
  rw [abs_mul, abs_mul]
  refine le_of_le_of_eq (b := (1 - ρ y) * k₂ y * (B * Kk * (c * ‖v‖ / (2 * δ)))) ?_ ?_
  · gcongr
  ring

theorem integrable_mixIntegrand (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) {k L : ℂ → ℝ}
    (hLm : Measurable L) (hL : ∀ w, |L w| ≤ c * ‖v‖ / ‖w‖) {Kk : ℝ}
    (hk : ∀ x, ρ x * |k x| ≤ Kk) {m : Measure ℂ}
    (hint : Integrable (fun y => (1 - ρ y) * k₂ y) m) (x : ℂ) :
    Integrable (fun y => (1 - ρ y) * k₂ y * (φ x * k x * L (x - y))) m := by
  refine (hint.const_mul (c * ‖v‖ / (2 * δ) * B * Kk)).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · exact (((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas).mul
      (measurable_const.mul (hLm.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
  · exact hd.abs_mixIntegrand_le hB hc v hL hk x y

/-- The far-region test functions converge. -/
theorem conv_mix (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂
        (fun w => bpzTruncLogDeriv n w v) (M ω) x ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) (M ω) x ∂M ω) := by
  have : IsProbabilityMeasure P := hp.hX.1
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  have hδ := hd.δ_pos
  set I₂ : Ω → ℝ := fun ω => ∫ y, (1 - ρ y) * k₂ y ∂M ω with hI₂
  have hI₂0 : ∀ ω, 0 ≤ I₂ ω := fun ω => integral_nonneg fun y =>
    mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  set C₀ : ℝ := ‖v‖ / (2 * δ) * B * K + 1 with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 ≤ ‖v‖ / (2 * δ) * B * K := by positivity
    linarith
  set V : Ω → ℝ := (C₀ * I₂ ·) with hV
  have hTn : ∀ (n : ℕ) w, |bpzTruncLogDeriv n w v| ≤ 1 * ‖v‖ / ‖w‖ := fun n w => by
    simpa using abs_bpzTruncLogDeriv_apply_le n w v
  have hKv : ∀ w, |bpzKern v w| ≤ 1 * ‖v‖ / ‖w‖ := fun w => by
    simpa using abs_bpzKern_le v w
  have hk₁ : ∀ (n : ℕ) x, ρ x * |bpzWardCutWeight γ q n kt x| ≤ K := fun n x =>
    (hd.rho_abs_cutWeight_le hK hK0 n x).1
  have hk₂ : ∀ x, ρ x * |k₂ x| ≤ K := fun x => (hd.rho_abs_cutWeight_le hK hK0 0 x).2
  have hTm : ∀ n : ℕ, Measurable (bpzTruncLogDeriv n · v) := fun n =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzTruncLogDeriv n)
  -- the joint measurability of the random test functions
  have hjoint : ∀ (k L : ℂ → ℝ), Measurable k → Measurable L →
      Measurable (fun p : Ω × ℂ => bpzMixTest φ ρ k k₂ L (M p.1) p.2) := by
    intro k L hk hL
    exact measurable_integral_finite_family M hp.hMm hp.hM.1
      (fun x y => (1 - ρ y) * k₂ y * (φ x * k x * L (x - y)))
      (((measurable_const.sub (hd.ρ_meas.comp measurable_snd)).mul
        (hd.k₂_meas.comp measurable_snd)).mul
        (((hd.phi_cont.measurable.comp measurable_fst).mul (hk.comp measurable_fst)).mul
          (hL.comp (measurable_fst.sub measurable_snd))))
  -- bounds by the far mass
  have hbound : ∀ (k L : ℂ → ℝ), (∀ w, |L w| ≤ 1 * ‖v‖ / ‖w‖) → (∀ x, ρ x * |k x| ≤ K) →
      ∀ᵐ ω ∂P, ∀ x, |bpzMixTest φ ρ k k₂ L (M ω) x| ≤ V ω := by
    intro k L hL hk
    filter_upwards [hp.k₂_int] with ω hω x
    refine (hd.abs_mixTest_le hB zero_le_one v hL hω x).trans ?_
    have h1 : 1 * ‖v‖ / (2 * δ) * B * (ρ x * |k x|) ≤ C₀ := by
      refine le_trans (mul_le_mul_of_nonneg_left (hk x) (by positivity)) ?_
      grind
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right h1 (hI₂0 ω)) rfl
  have hsupp : ∀ (k L : ℂ → ℝ) ω x, R < ‖x‖ → bpzMixTest φ ρ k k₂ L (M ω) x = 0 := by
    intro k L ω x hx
    unfold bpzMixTest
    simp [hd.phi_zero_of_rho_zero (hR x hx)]
  refine (bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc).tendstoInMeasure_random_test
    (fun n ω x => bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂ (bpzTruncLogDeriv n · v)
      (M ω) x)
    (fun ω => bpzMixTest φ ρ k₂ k₂ (bpzKern v) (M ω))
    (fun n => hjoint _ _ (hd.measurable_cutWeight n) (hTm n))
    (hjoint _ _ hd.k₂_meas (measurable_bpzKern v)) hR0 (V := V) (((measurable_integral_measure ((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas)).comp hp.hMm).const_mul C₀)
    (fun ω => mul_nonneg (by linarith) (hI₂0 ω))
    (fun n => hbound _ _ (hTn n) (hk₁ n)) (hbound _ _ hKv hk₂)
    (fun n => hsupp _ _) (hsupp _ _) ?_ ?_
  · -- equicontinuity
    intro ε hε
    set a : ℂ → ℝ := fun x => φ x * k₂ x with ha
    have hac : Continuous a := by
      have h : a = fun x => (φ x * kt x) * normPlus x ^ (4 + γ ^ 2 * q) := by
        funext x; simp [ha, hd.k₂_eq]; ring
      rw [h]
      exact hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
        (bpz_normPlus_pos x).ne')
    have has : HasCompactSupport a := bpz_hasCompactSupport_of_ball fun x hx => by
      simp only [ha]; rw [hd.phi_zero_of_rho_zero (hR x hx), zero_mul]
    obtain ⟨Ba, hBa⟩ := hac.bounded_above_of_compact_support has
    set Ba' : ℝ := max Ba 0
    have hBa' : ∀ z, |a z| ≤ Ba' := fun z => by
      bound
    have hη : 0 < 2 * δ := by positivity
    set e : ℝ := ε / 2 * (2 * δ) / (‖v‖ + 1) with he
    obtain ⟨δa, hδa, hua⟩ := bpz_unifCont_of_compact hac has e (by positivity)
    set δk : ℝ := ε / 2 * (2 * δ) ^ 2 / (3 * (Ba' + 1) * (‖v‖ + 1)) with hδk
    have hδkp : 0 < δk := by positivity
    refine ⟨min δa δk, by positivity, ?_⟩
    filter_upwards [hp.k₂_int] with ω hω x x' hxx'
    have h1 := hxx'.trans (min_le_left _ _)
    have h2 := hxx'.trans (min_le_right _ _)
    have hpt : ∀ y, |(1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) -
        (1 - ρ y) * k₂ y * (φ x' * k₂ x' * bpzKern v (x' - y))| ≤ ε * ((1 - ρ y) * k₂ y) := by
      intro y
      have hw : 0 ≤ (1 - ρ y) * k₂ y :=
        mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
      by_cases hρy : ρ y = 1
      · simp [hρy]
      have hsep : ∀ z, a z ≠ 0 → 2 * δ ≤ ‖z - y‖ := fun z hz => by
        have hφz : φ z ≠ 0 := fun h => hz (by grind)
        exact hd.sep z (subset_tsupport φ hφz) y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)
      have heq : (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) -
          (1 - ρ y) * k₂ y * (φ x' * k₂ x' * bpzKern v (x' - y)) =
          (1 - ρ y) * k₂ y * (a x * bpzKern v (x - y) - a x' * bpzKern v (x' - y)) := by
        ring
      rw [heq, abs_mul, abs_of_nonneg hw, mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ hw
      refine (bpz_weighted_kern_sub_le hη hBa' v y hsep x x').trans ?_
      have hA : |a x - a x'| * (‖v‖ / (2 * δ)) ≤ ε / 2 := by
        calc |a x - a x'| * (‖v‖ / (2 * δ)) ≤ e * (‖v‖ / (2 * δ)) :=
              mul_le_mul_of_nonneg_right (hua x x' h1) (by positivity)
          _ = ε / 2 * (‖v‖ / (‖v‖ + 1)) := by rw [he]; field_simp
          _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
          _ = ε / 2 := mul_one _
      have hB : Ba' * (3 * ‖v‖ * ‖x - x'‖ / (2 * δ) ^ 2) ≤ ε / 2 := by
        have hfrac := bpz_frac_mul_le_one (le_max_right Ba 0) (norm_nonneg v)
        calc Ba' * (3 * ‖v‖ * ‖x - x'‖ / (2 * δ) ^ 2) ≤ Ba' * (3 * ‖v‖ * δk / (2 * δ) ^ 2) := by
              gcongr
          _ = ε / 2 * (Ba' * ‖v‖ / ((Ba' + 1) * (‖v‖ + 1))) := by rw [hδk]; field_simp
          _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ε / 2 := mul_one _
      linarith
    have hI1 := hd.integrable_mixIntegrand hB zero_le_one v (measurable_bpzKern v)
      hKv hk₂ hω x
    have hI2 := hd.integrable_mixIntegrand hB zero_le_one v (measurable_bpzKern v)
      hKv hk₂ hω x'
    unfold bpzMixTest
    rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hω.const_mul ε) (Eventually.of_forall fun y => ?_)).trans
      ?_
    · exact hpt y
    · rw [integral_const_mul]
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hI₂0 ω) hC₀1) hε.le) rfl
  · -- uniform convergence
    intro ε hε
    set ε' : ℝ := ε * (2 * δ) / ((B + 1) * (‖v‖ + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    have htail : ∀ᶠ n : ℕ in atTop, Real.exp (-n) < 2 * δ :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by positivity))
    filter_upwards [hd.cutWeight_tendsto ε' hε'0, htail] with n hn htn
    filter_upwards [hp.k₂_int] with ω hω x
    have hpt : ∀ y, |(1 - ρ y) * k₂ y * (φ x * bpzWardCutWeight γ q n kt x *
        bpzTruncLogDeriv n (x - y) v) - (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y))| ≤
        ε * ((1 - ρ y) * k₂ y) := by
      intro y
      have hw : 0 ≤ (1 - ρ y) * k₂ y :=
        mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
      by_cases hφx : φ x = 0
      · simp only [hφx, zero_mul, mul_zero, sub_self, abs_zero]; positivity
      by_cases hρy : ρ y = 1
      · simp [hρy]
      have hxt := subset_tsupport φ hφx
      have hsep := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hρy)
      have hT :=
        bpzTruncLogDeriv_apply_eq_kern n (lt_of_lt_of_le htn hsep) v
      have hdk := hn x (hd.rho_eq_one hxt ▸ one_ne_zero)
      rw [← hd.k₂_eq] at hdk
      have hKb :=
        (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left (norm_nonneg v) (by positivity)
          hsep)
      rw [hT]
      conv_lhs => rhs; equals (1 - ρ y) * k₂ y * (φ x * (bpzWardCutWeight γ q n kt x - k₂ x) * bpzKern v (x - y)) =>
        ring
      rw [abs_mul, abs_of_nonneg hw, mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ hw
      rw [abs_mul, abs_mul]
      have hφb := hB x
      refine le_of_le_of_eq (b := ε * 1) ?_ ?_
      · trans B * ε' * (‖v‖ / (2 * δ))
        · gcongr
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one hB0 (norm_nonneg v)) hε.le)
        rw [hε']; field_simp
      exact mul_one _
    unfold bpzMixTest
    rw [← integral_sub (hd.integrable_mixIntegrand hB zero_le_one v (hTm n)
      (hTn n) (hk₁ n) hω x) (hd.integrable_mixIntegrand hB zero_le_one v (measurable_bpzKern v)
      hKv hk₂ hω x), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hω.const_mul ε) (Eventually.of_forall fun y => ?_)).trans
      ?_
    · exact hpt y
    · rw [integral_const_mul]
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hI₂0 ω) hC₀1) hε.le) rfl

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # The symmetrized cutoff Ward identity at integer cutoffs

For every integer cutoff below the separation scale, the cutoff Ward identity holds with the
cutoff chaos replaced by its finite version and the right side written through the antisymmetrized
cutoff kernel and the far-region test function. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

namespace BPZLimitData

/-- Uniform bounds for the cutoff-region weights. -/
theorem cutWeight_mul_bdd (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) x, |φ x * bpzWardCutWeight γ q n kt x| ≤ C ∧
      |ρ x * bpzWardCutWeight γ q n kt x| ≤ C := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  refine ⟨(B + 1) * K, by positivity, fun n x => ?_⟩
  have h := (hd.rho_abs_cutWeight_le hK hK0 n x).1
  constructor
  · rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (hd.abs_phi_le hB x) (abs_nonneg _)) ?_
    trans B * K
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h hB0)
      ring
    nlinarith
  · rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
    nlinarith

/-- The cutoff Ward identity in symmetrized form, with the finite cutoff chaos. -/
theorem cutoff_identity_sym (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) {n : ℕ}
    (hn : BPZWardData γ q n δ ρ kt k₂ φ D) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q n kt) k₂ (bpzCutChaos P Xc γ n ω) (M ω) ^ (-q) *
        ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂bpzCutChaos P Xc γ n ω ∂P =
      ∫ ω, q * (bpzMixedReal ρ (bpzWardCutWeight γ q n kt) k₂ (bpzCutChaos P Xc γ n ω) (M ω) ^
        (-q - 1) * (γ ^ 2 * ((∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt)
          (fun w => bpzLamDeriv n w v) x y ∂bpzCutChaos P Xc γ n ω ∂bpzCutChaos P Xc γ n ω) +
          ∫ x, bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂ (fun w => bpzTruncLogDeriv n w v)
            (M ω) x ∂bpzCutChaos P Xc γ n ω))) ∂P := by
  have hid := bpzWard_cutoff_identity hn hp v
  rw [← integral_const_mul] at hid
  have hae := bpzCutChaos_ae_eq P X hp.hX Xc hp.hXc γ n
  obtain ⟨C, hC0, hC⟩ := hd.cutWeight_mul_bdd
  trans ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q n kt) k₂ (regularizedGMC P Xc γ n ω)
    (M ω) ^ (-q) * ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂regularizedGMC P Xc γ n ω ∂P
  · refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  refine Eq.trans hid ?_
  refine integral_congr_ae ?_
  filter_upwards [hae, hp.k₂_int] with ω hω h2
  have := bpzCutChaos_isFiniteMeasure P Xc γ n ω
  have := hp.hM.1 ω
  rw [← hω, bpz_cutoff_sym_identity hd.phi_cont.measurable hd.ρ_meas
    (hd.measurable_cutWeight n) hd.k₂_meas (fun x => (hC n x).1) (fun x => (hC n x).2) h2 v]

end BPZLimitData

end DOZZ.Proofs

end

section

/-! # Uniform domination of the symmetrized cutoff Ward identity

Both sides of the symmetrized cutoff Ward identity are bounded, uniformly in the cutoff, by a
multiple of `Î^{1-q}`, where `Î` is the mixed mass: the left integral is at most a multiple of the
cutoff part `∫ ρ k₁ dM_n ≤ Î`, the symmetric double integral at most a multiple of its square, and
the far-region term at most a multiple of `∫ ρ k₁ dM_n · ∫ (1 − ρ) k₂ dM ≤ Î²`. Since `Î` dominates
a multiple of the far-set chaos mass, which has all negative moments, the bound is integrable. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_rpow_neg_mul_le {I A q : ℝ} (hI : 0 < I) (hAI : A ≤ I) :
    I ^ (-q) * A ≤ I ^ (1 - q) := by
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hAI (Real.rpow_nonneg hI.le _)) ?_
  rw [(Real.rpow_add_one hI.ne' _).symm]
  ring_nf

theorem bpz_rpow_neg_sub_one_mul_le {I A B q : ℝ} (hI : 0 < I) (hAI : A ≤ I) (hB0 : 0 ≤ B)
    (hBI : B ≤ I) : I ^ (-q - 1) * (A * B) ≤ I ^ (1 - q) := by
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul hAI hBI hB0 hI.le) (Real.rpow_nonneg hI.le _)) ?_
  trans I ^ (-q - 1 + 1 + 1)
  · rw [Real.rpow_add_one hI.ne', Real.rpow_add_one hI.ne']; ring
  ring_nf

namespace BPZLimitData

theorem cutWeight_nonneg (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (r : ℝ) (y : ℂ) :
    0 ≤ bpzWardCutWeight γ q r kt y := by
  unfold bpzWardCutWeight
  have := hd.kt_nonneg y
  have := Real.rpow_nonneg (bpz_normPlus_pos y).le 4
  positivity

/-- The far mass dominates a multiple of the far-set chaos mass. -/
theorem far_mass_lower (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, c * (M ω D).toReal ≤ ∫ y, (1 - ρ y) * k₂ y ∂M ω := by
  obtain ⟨c, hc, hck⟩ := hd.D_low
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp.k₂_int] with ω hint
  exact bpz_integral_lower_on_set hd.D_meas hint
    (fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
    (fun y hy => by rw [hd.D_rho y hy, sub_zero, one_mul]; exact hck y hy)

/-- The left integral is bounded by the cutoff part of the mixed mass. -/
theorem abs_leftInt_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (m : Measure ℂ) [IsFiniteMeasure m],
      |∫ x, bpzWardLeftWeight γ q n kt φ v x ∂m| ≤
        C * ∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  have hf'c := hd.continuous_fderiv_apply v
  obtain ⟨Rφ, hRφ⟩ := hd.φ_compact.isCompact.isBounded.exists_norm_le
  have hf's : ∀ x, max Rφ 0 < ‖x‖ → fderiv ℝ (fun x => φ x * kt x) x v = 0 := fun x hx =>
    bpz_fderiv_mul_zero_of_notMem v (fun h => by
      have := (hRφ x h).trans (le_max_left Rφ 0); linarith)
  obtain ⟨B₁, hB₁⟩ := hf'c.bounded_above_of_compact_support (bpz_hasCompactSupport_of_ball hf's)
  set C : ℝ := max B₁ 0 / c with hCdef
  refine ⟨C, by positivity, fun n m _ => ?_⟩
  have hpt : ∀ x, |bpzWardLeftWeight γ q n kt φ v x| ≤
      C * (ρ x * bpzWardCutWeight γ q n kt x) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hkt := lt_of_lt_of_le hc (hck x hx)
      conv_lhs => rhs; equals fderiv ℝ (fun x => φ x * kt x) x v / kt x *
        bpzWardCutWeight γ q n kt x =>
        unfold bpzWardLeftWeight bpzWardCutWeight
        field_simp
      rw [hd.rho_eq_one hx, one_mul, abs_mul, abs_of_nonneg (hd.cutWeight_nonneg n x)]
      apply mul_le_mul_of_nonneg_right _ (hd.cutWeight_nonneg n x)
      rw [abs_div, abs_of_pos hkt, div_le_div_iff₀ hkt hc]
      bound
    · unfold bpzWardLeftWeight
      rw [bpz_fderiv_mul_zero_of_notMem v hx]
      simpa using mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x) (hd.cutWeight_nonneg n x))
  have hρk : ∀ x, |ρ x * bpzWardCutWeight γ q n kt x| ≤ K := fun x => by
    rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
    exact (hd.rho_abs_cutWeight_le hK hK0 n x).1
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrable_of_bdd_finite (hd.ρ_meas.mul (hd.measurable_cutWeight n)) hρk).const_mul C) (Eventually.of_forall fun x => hpt x)

/-- The symmetric double integral is bounded by the square of the cutoff part. -/
theorem abs_symInt_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (m : Measure ℂ) [IsFiniteMeasure m],
      |∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (bpzLamDeriv n · v) x y ∂m ∂m|
        ≤ C * ((∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m) *
          ∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m) := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  set C : ℝ := 2 * ‖v‖ * (Lφ + B / δ) with hCdef
  refine ⟨C, by positivity, fun n m _ => ?_⟩
  set w : ℂ → ℝ := fun x => ρ x * bpzWardCutWeight γ q n kt x with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => mul_nonneg (hd.ρ_nonneg x) (hd.cutWeight_nonneg n x)
  have hwb : ∀ x, |w x| ≤ K := fun x => by
    rw [abs_of_nonneg (hw0 x)]
    have := (hd.rho_abs_cutWeight_le hK hK0 n x).1
    rwa [abs_of_nonneg (hd.cutWeight_nonneg n x)] at this
  have hHm := measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas (hd.measurable_cutWeight n)
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n))
  have hpt : ∀ x y, |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w' => bpzLamDeriv n w' v) x y|
      ≤ C * (w x * w y) := by
    intro x y
    have := hd.abs_symKer_le (k := bpzWardCutWeight γ q n kt)
      hB hLφ zero_le_two v (abs_bpzLamDeriv_apply_le n · v) x y
    simp only [abs_of_nonneg (hd.cutWeight_nonneg n x), abs_of_nonneg (hd.cutWeight_nonneg n y)]
      at this
    exact this
  have hbd : ∀ x y, |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (bpzLamDeriv n · v) x y|
      ≤ C * (K * K) := fun x y =>
    (hpt x y).trans (mul_le_mul_of_nonneg_left (mul_le_mul ((le_abs_self _).trans (hwb x))
      ((le_abs_self _).trans (hwb y)) (hw0 y) hK0) (by positivity))
  have hIw : Integrable w m := integrable_of_bdd_finite (hd.ρ_meas.mul (hd.measurable_cutWeight n)) hwb
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_of_le_of_eq (b := ∫ x, C * w x * ∫ y, w y ∂m ∂m) ?_ ?_
  · refine integral_mono (bpz_integrable_inner hHm hbd).norm
      ((hIw.const_mul C).mul_const _) fun x => ?_
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (bpz_integrable_slice hHm hbd x).norm (hIw.const_mul _) fun y => ?_)
    rw [Real.norm_eq_abs]
    grind
  rw [integral_mul_const, integral_const_mul]; ring

/-- The far-region term is bounded by the product of the cutoff part and the far mass. -/
theorem abs_mixInt_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (m₁ m₂ : Measure ℂ) [IsFiniteMeasure m₁],
      Integrable (fun y => (1 - ρ y) * k₂ y) m₂ →
      |∫ x, bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂ (bpzTruncLogDeriv n · v) m₂ x
          ∂m₁| ≤ C * ((∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m₁) *
            ∫ y, (1 - ρ y) * k₂ y ∂m₂) := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  have hδ := hd.δ_pos
  set C : ℝ := 1 * ‖v‖ / (2 * δ) * B with hCdef
  refine ⟨C, by positivity, fun n m₁ m₂ _ hint => ?_⟩
  set I₂ : ℝ := ∫ y, (1 - ρ y) * k₂ y ∂m₂
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun y =>
    mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
  have hpt : ∀ x, |bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂
      (bpzTruncLogDeriv n · v) m₂ x| ≤ C * I₂ * (ρ x * bpzWardCutWeight γ q n kt x) := by
    intro x
    have := hd.abs_mixTest_le (k := bpzWardCutWeight γ q n kt)
      hB zero_le_one v (fun w => by
        simpa using abs_bpzTruncLogDeriv_apply_le n w v) hint x
    rw [abs_of_nonneg (hd.cutWeight_nonneg n x)] at this
    refine le_of_le_of_eq this ?_
    ring
  have hwb : ∀ x, |ρ x * bpzWardCutWeight γ q n kt x| ≤ K := fun x => by
    rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
    exact (hd.rho_abs_cutWeight_le hK hK0 n x).1
  have hIw : Integrable (fun x => ρ x * bpzWardCutWeight γ q n kt x) m₁ :=
    integrable_of_bdd_finite (hd.ρ_meas.mul (hd.measurable_cutWeight n)) hwb
  refine (norm_integral_le_of_norm_le (hIw.const_mul _)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hpt x)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

end BPZLimitData

end DOZZ.Proofs

end
