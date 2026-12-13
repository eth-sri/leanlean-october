/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardLimitClean

/-! # The Ward identity for the degenerate four-point weight -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The open region where the degenerate four-point weight is smooth and positive. -/
def bpzRegular (z : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ z}

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem bpzTildeWeight_nonneg (z x : ℂ) : 0 ≤ bpzTildeWeight γ χ α₁ α₂ z x := by
  unfold bpzTildeWeight
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem bpzSoftWeight_zero_eq (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x =
      bpzTildeWeight γ χ α₁ α₂ z x * normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) := by
  unfold bpzSoftWeight bpzBaseWeight bpzTildeWeight
  have hn : (Complex.normSq (x - z) + (0 : ℝ) ^ 2) ^ (γ * χ / 2) = ‖x - z‖ ^ (γ * χ) := by
    rw [show ((0 : ℝ) ^ 2) = 0 by norm_num, add_zero, Complex.normSq_eq_norm_sq,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hn]; ring

/-- The degenerate four-point weight is almost surely integrable against the chaos. -/
theorem bpz_fourPoint_integrable_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (M ω) := by
  filter_upwards [bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 0 z hz0 hz1] with ω hω
  refine ⟨(measurable_bpzSoftWeight 0 z).aestronglyMeasurable, ?_⟩
  rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => bpzSoftWeight_nonneg 0 z x)]

/-- **The Ward identity for the degenerate four-point weight.** -/
theorem bpz_fourPoint_ward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 0 ≤ fourPointSExp γ (-χ) α₁ α₂ α₃)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ bpzRegular z) (v : ℂ) :
    ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1)) *
        ∫ x, fderiv ℝ (fun x => φ x * bpzTildeWeight γ χ α₁ α₂ z x) x v *
          normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P =
      ∫ ω, (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) *
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^
          (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P := by
  set q : ℝ := fourPointSExp γ (-χ) α₁ α₂ α₃ + 1
  have hq : 4 + γ ^ 2 * q = γ * (α₁ + α₂ + α₃ - χ) := by
    dsimp [q, fourPointSExp, Q]; field_simp; ring
  obtain ⟨Xc, hXc, -⟩ := hM.2
  set U := bpzRegular z
  set kt := bpzTildeWeight γ χ α₁ α₂ z
  have hUopen : IsOpen U := by
    rw [show U = {x | x ≠ 0} ∩ ({x | x ≠ 1} ∩ {x | x ≠ z}) by ext x; simp [U, bpzRegular]]
    exact isOpen_ne.inter (isOpen_ne.inter isOpen_ne)
  have hktDiff {x : ℂ} (hx : x ∈ U) : ContDiffAt ℝ 1 kt x := by
    have hpow {c : ℂ} (hxc : x ≠ c) (p : ℝ) : ContDiffAt ℝ 1 (fun y => ‖y - c‖ ^ p) x :=
      ((contDiffAt_norm ℝ (sub_ne_zero.mpr hxc)).comp x (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))
    exact ((hpow hx.2.2 _).mul (by simpa using hpow (c := 0) hx.1 (-(γ * α₁)))).mul (hpow hx.2.1 _)
  set p₀ : ℂ := ((‖z‖ + 2 : ℝ) : ℂ)
  have hp₀n : ‖p₀‖ = ‖z‖ + 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hp₀U : p₀ ∈ U := ⟨fun h => by have := congrArg norm h; rw [hp₀n, norm_zero] at this; linarith [norm_nonneg z],
    fun h => by have := congrArg norm h; rw [hp₀n, norm_one] at this; linarith [norm_nonneg z],
    fun h => by have := congrArg norm h; rw [hp₀n] at this; linarith⟩
  set K : Set ℂ := tsupport φ ∪ {p₀}
  have hKc : IsCompact K := hφc.isCompact.union isCompact_singleton
  have hKU : K ⊆ U := Set.union_subset hφU (Set.singleton_subset_iff.mpr hp₀U)
  have hKne : K.Nonempty := ⟨p₀, Or.inr rfl⟩
  obtain ⟨δ₀, hδ₀, hsub⟩ := hKc.exists_cthickening_subset_open hUopen hKU
  set δ : ℝ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  let ρ : ℂ → ℝ := fun y => max 0 (min 1 ((3 * δ - Metric.infDist y K) / δ))
  have hρc : Continuous ρ := continuous_const.max (continuous_const.min
    ((continuous_const.sub (Metric.continuous_infDist_pt K)).div_const _))
  set L : Set ℂ := Metric.cthickening (3 * δ) K
  have hLc : IsCompact L := hKc.cthickening
  have hLU : L ⊆ U := by rwa [show 3 * δ = δ₀ by dsimp [δ]; ring]
  have hρL : ∀ y, ρ y ≠ 0 → y ∈ L := fun y hy => by
    have hlt : Metric.infDist y K < 3 * δ := by
      by_contra h; push Not at h; apply hy
      exact max_eq_left (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    obtain ⟨x, hxK, hxy⟩ := (Metric.infDist_lt_iff hKne).mp hlt
    exact Metric.mem_cthickening_of_dist_le y x _ K hxK hxy.le
  obtain ⟨RL, hRL⟩ := hLc.isBounded.exists_norm_le
  set R : ℝ := max (max RL ‖z‖) 0 + 1
  have hR0 : 0 ≤ R := by positivity
  have hzR : ‖z‖ ≤ R := by linarith [le_max_right RL ‖z‖, le_max_left (max RL ‖z‖) 0]
  have hktc : ContinuousOn kt U := fun x hx => (hktDiff hx).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hktc.mono hLU)
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hKne (hktc.mono hKU)
  obtain ⟨c, hc, hck⟩ := bpzSoftWeight_ge_on_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) R hR0
  have hd : BPZLimitData γ q δ ρ kt (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) φ (bpzFarBall R) := {
    γ_pos := hγ, q_ge := by linarith, δ_pos := hδ
    ρ_meas := hρc.measurable, ρ_nonneg := fun _ => le_max_left _ _, ρ_le_one := fun _ => max_le zero_le_one (min_le_left _ _)
    ρ_bdd := ⟨RL, fun y hy => by by_contra h; linarith [hRL y (hρL y h)]⟩
    kt_meas := by unfold kt bpzTildeWeight; fun_prop
    kt_nonneg := bpzTildeWeight_nonneg z
    kt_bdd := ⟨B, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB y (hρL y hy))⟩
    ρkt_cont := continuous_iff_continuousAt.mpr fun x => by
      by_cases hx : x ∈ U
      · exact hρc.continuousAt.mul (hktDiff hx).continuousAt
      · refine continuousAt_const.congr (Filter.EventuallyEq.symm ?_)
        filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds (fun h => hx (hLU h))] with y hy
        rw [show ρ y = 0 by by_contra h; exact hy (hρL y h), zero_mul]
    k₂_eq := fun y => by rw [bpzSoftWeight_zero_eq, hq]
    f_C1 := contDiff_iff_contDiffAt.mpr fun x => by
      by_cases hx : x ∈ U
      · exact hφ.contDiffAt.mul (hktDiff hx)
      · refine contDiffAt_const.congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hx (hφU h))] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    φ_compact := hφc
    φ_lip := by obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero; exact ⟨C, hC⟩
    kt_pos := ⟨kt x₀, by
      obtain ⟨hx0, hx1, hxz⟩ := hKU hx₀K; unfold kt bpzTildeWeight
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)) _)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx1)) _),
      fun x hx => hx₀min (Or.inl hx)⟩
    sep := fun x hx y hy => by
      have h : 2 * δ < Metric.infDist y K := by
        by_contra h; push Not at h
        have h1 : 1 ≤ (3 * δ - Metric.infDist y K) / δ := (le_div_iff₀ hδ).mpr (by linarith)
        exact lt_irrefl _ (by rwa [show ρ y = 1 by dsimp [ρ]; rw [min_eq_left h1, max_eq_right zero_le_one]] at hy)
      have := Metric.infDist_le_dist_of_mem (x := y) (show x ∈ K from Or.inl hx)
      rw [dist_eq_norm, norm_sub_rev] at this; linarith
    D_meas := bpzFarBall_measurableSet R
    D_rho := fun y hy => by
      by_contra h
      have h1 := hRL y (hρL y h)
      unfold bpzFarBall at hy; rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 := norm_sub_norm_le (((R + 4 : ℝ)) : ℂ) y
      rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
      linarith [le_max_left RL ‖z‖, le_max_left (max RL ‖z‖) 0]
    D_low := ⟨c, hc, fun y hy => hck z hzR 0 le_rfl zero_le_one y hy⟩
    D_bdd := by obtain ⟨Rd, hRd⟩ := (bpzFarBall_bounded R).exists_norm_le; exact ⟨Rd, hRd⟩ }
  have hp : BPZWardProb P X γ M Xc ρ (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (bpzFarBall R) := {
    hX := hX, γ2 := hγ2, hM := hM, hMm := hMm, hXc := hXc
    k₂_int := by
      filter_upwards [bpz_fourPoint_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hz0 hz1] with ω hω
      refine hω.mono' ((measurable_const.sub hd.ρ_meas).mul (measurable_bpzSoftWeight 0 z)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      have hk := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hd.ρ_le_one y]) hk)]
      nlinarith [hd.ρ_nonneg y]
    D_neg := fun p hp => bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R p hp }
  have h := hd.ward_limit_clean hp v
  rwa [hq] at h

end DOZZ.Proofs
