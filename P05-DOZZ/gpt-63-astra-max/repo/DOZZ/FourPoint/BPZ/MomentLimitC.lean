/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.FourPointWardExt

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Topology

/-! # Continuity of the softened masses at `ε = 0`, jointly in the root

For `0 < a ≤ 1`, a nonnegative measurable weight `w` and a measure `m` on `ℂ` for which both
`|x − z₀|^{2a} w(x)` and `w(x)` are integrable, we prove by dominated convergence that, along
sequences `εₙ → 0` (with `0 ≤ εₙ ≤ 1`) and `zₙ → z₀`,

* the softened mass `∫ (|x − zₙ|² + εₙ²)^a w(x) dm(x)` converges to the unsoftened mass at `z₀`;
* the derivative masses `∫ w(x) 1_{|x − z₀| ≥ r} D_z^k (|x − zₙ|² + εₙ²)^a dm(x)` of the far part
  of the weight converge to their values at `(0, z₀)`, for `k = 1, 2` and every `r > 0`.

The dominating function comes from the comparison
`(|x − z|² + ε²)^a ≤ 4 (|x − z₀|^{2a} + 1)` for `|z − z₀| ≤ 1` and `0 ≤ ε ≤ 1`, together with the
bound by the softened weight itself of the derivatives away from the root. We also record the
uniform far bounds of the derivative masses by multiples of the softened mass, for roots within
`r / 2` of `z₀`. -/

/-! ### Domination near the base point -/

/-- Domination of the softened weight near the base point. -/
theorem bpzSoft_rpow_le_near {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {x z z₀ : ℂ} (hz : ‖z - z₀‖ ≤ 1) :
    (Complex.normSq (x - z) + ε ^ 2) ^ a ≤ 4 * (Complex.normSq (x - z₀) ^ a + 1) := by
  have ht0 : 0 ≤ Complex.normSq (x - z₀) := Complex.normSq_nonneg _
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0 hε1
  have hz2 : ‖z - z₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have htri : ‖x - z‖ ≤ ‖x - z₀‖ + ‖z - z₀‖ := by
    refine le_of_eq_of_le ?_ (norm_sub_le _ _)
    ring
  have hsq : ‖x - z‖ ^ 2 ≤ 2 * ‖x - z₀‖ ^ 2 + 2 * ‖z - z₀‖ ^ 2 := by
    nlinarith [norm_nonneg (x - z), norm_nonneg (x - z₀), norm_nonneg (z - z₀),
      sq_nonneg (‖x - z₀‖ - ‖z - z₀‖)]
  have hbase : Complex.normSq (x - z) + ε ^ 2 ≤ 3 * (Complex.normSq (x - z₀) + 1) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    linarith [sq_nonneg ‖x - z₀‖]
  have h3 := le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1) (Real.rpow_one 3)
  have h1 : (Complex.normSq (x - z₀) + 1) ^ a ≤ Complex.normSq (x - z₀) ^ a + 1 := by
    have h := Real.rpow_add_le_add_rpow ht0 zero_le_one ha.le ha1
    rwa [Real.one_rpow] at h
  have hP : 0 ≤ Complex.normSq (x - z₀) ^ a + 1 := by positivity
  refine le_trans (Real.rpow_le_rpow (bpzSoft_normSq_add_nonneg ε _) hbase ha.le) ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  trans 3 * (Complex.normSq (x - z₀) ^ a + 1)
  · gcongr
  linarith

/-- Domination of the softened weight times `w` near the base point. -/
theorem bpzSoft_rpow_mul_le_near {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {x z z₀ : ℂ} (hz : ‖z - z₀‖ ≤ 1) :
    (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ≤
      4 * (Complex.normSq (x - z₀) ^ a * w x) + 4 * w x :=
  calc (Complex.normSq (x - z) + ε ^ 2) ^ a * w x
      ≤ (4 * (Complex.normSq (x - z₀) ^ a + 1)) * w x :=
        mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_near ha ha1 hε0 hε1 hz) (hw0 x)
    _ = 4 * (Complex.normSq (x - z₀) ^ a * w x) + 4 * w x := by ring

/-- The softened mass is finite at every root within distance `1` of `z₀`, uniformly in the
softening `0 ≤ ε ≤ 1`. -/
theorem bpzSoft_integrable_near {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ}
    {z₀ : ℂ} (hint : Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) m)
    (hintw : Integrable w m) {z : ℂ} (hz : ‖z - z₀‖ ≤ 1) :
    Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m := by
  refine Integrable.mono' ((hint.const_mul 4).add (hintw.const_mul 4))
    ((bpzSoft_measurable_rpow a ε z).mul hw).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) (hw0 x))]
  exact bpzSoft_rpow_mul_le_near ha ha1 hε0 hε1 hw0 hz

/-- If `x` is at distance at least `r` from `z₀` and the root `z` is within `r / 2` of `z₀`, then
`x` is at distance at least `r / 2` from `z`. -/
theorem bpzSoft_half_le_norm_sub {r : ℝ} {x z z₀ : ℂ} (hx : r ≤ ‖x - z₀‖)
    (hz : ‖z - z₀‖ ≤ r / 2) : r / 2 ≤ ‖x - z‖ := by
  have h : ‖x - z₀‖ ≤ ‖x - z‖ + ‖z - z₀‖ := by
    refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring
  linarith

/-- The softened base `|x − z₀|² + ε²` is positive at points `x` at distance at least `r > 0`
from `z₀`. -/
theorem bpzSoft_base_pos_of_le_norm {r ε : ℝ} (hr : 0 < r) {x z₀ : ℂ} (hx : r ≤ ‖x - z₀‖) :
    0 < Complex.normSq (x - z₀) + ε ^ 2 :=
  lt_of_lt_of_le (pow_pos (lt_of_lt_of_le hr hx) 2) (bpzSoft_norm_sq_le_base ε x z₀)

/-! ### Measurability in the integration variable -/

/-- The first derivative of the softened factor is a.e. strongly measurable in `x` (for every
`ε`, including `ε = 0`). -/
theorem bpzSoftDeriv_aestronglyMeasurable (a ε : ℝ) (z : ℂ) (m : Measure ℂ) :
    AEStronglyMeasurable (bpzSoftDeriv a ε · z) m := by
  have hbase : Measurable (fun x => Complex.normSq (x - z) + ε ^ 2) := by fun_prop
  exact ((hbase.pow_const (a - 1)).const_mul _).aestronglyMeasurable.smul ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable

/-- The second derivative of the softened factor is a.e. strongly measurable in `x` (for every
`ε`, including `ε = 0`). -/
theorem bpzSoftDeriv2_aestronglyMeasurable (a ε : ℝ) (z : ℂ) (m : Measure ℂ) :
    AEStronglyMeasurable (bpzSoftDeriv2 a ε · z) m := by
  have hbase : Measurable (fun x => Complex.normSq (x - z) + ε ^ 2) := by fun_prop
  have hc2 : Measurable
      (fun x => 4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) :=
    (hbase.pow_const (a - 2)).const_mul _
  have hc1 : Measurable
      (fun x => 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) :=
    (hbase.pow_const (a - 1)).const_mul _
  have hL : Continuous (fun x => innerSL ℝ (x - z)) :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact (hc2.aestronglyMeasurable.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL).aestronglyMeasurable).add
    (hc1.aestronglyMeasurable.smul aestronglyMeasurable_const)

/-! ### The mass is continuous at `ε = 0` -/

/-- The softened mass is continuous at `ε = 0` jointly in the root. -/
theorem bpz_tendsto_softMassReal {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) m)
    (hintw : Integrable w m) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => bpzSoftMassReal a (εs n) w m (zs n)) atTop
      (𝓝 (bpzSoftMassReal a 0 w m z₀)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * ((Complex.normSq (x - z₀)) ^ a * w x) + 4 * w x) ?_ ?_
    ((hint.const_mul 4).add (hintw.const_mul 4)) ?_
  · exact Eventually.of_forall fun n =>
      ((bpzSoft_measurable_rpow a _ _).mul hw).aestronglyMeasurable
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually (ge_mem_nhds one_pos))] with n hn
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) (hw0 x))]
    exact bpzSoft_rpow_mul_le_near ha ha1 (hε0 n) (hε1 n) hw0 hn
  · refine Eventually.of_forall fun x => ?_
    have hbase : ContinuousAt
        (fun p => Complex.normSq (x - p.2) + p.1 ^ 2) (0, z₀) := by fun_prop
    exact ((hbase.rpow_const (Or.inr ha.le)).tendsto.comp (hε.prodMk_nhds hz)).mul_const (w x)

/-! ### The far parts of the derivative masses -/

/-- Pointwise bound of the far part of a weighted integrand: if `d` is bounded by `K P` whenever
`‖x − z₀‖ ≥ r`, then `1_{‖x − z₀‖ ≥ r} w(x) • d` is bounded by `K P w(x)`. -/
theorem bpz_norm_ite_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℂ → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) {r K P : ℝ} (hK : 0 ≤ K) (hP : 0 ≤ P) {x z₀ : ℂ} {d : E}
    (hd : r ≤ ‖x - z₀‖ → ‖d‖ ≤ K * P) :
    ‖(if r ≤ ‖x - z₀‖ then w x else 0) • d‖ ≤ K * (P * w x) := by
  have hwx := hw0 x
  by_cases hx : r ≤ ‖x - z₀‖
  · rw [ite_eq_left hx, norm_smul, Real.norm_of_nonneg hwx]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hd hx) hwx) ?_
    ring
  · rw [ite_eq_right hx, zero_smul, norm_zero]
    positivity

/-- Dominated convergence for the far part of a kernel `D ε x z` which is jointly continuous in
`(ε, z)` at `(0, z₀)` for `‖x − z₀‖ ≥ r`, and bounded there by `K` times the softened weight. -/
theorem bpz_tendsto_integral_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a r K : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hr : 0 < r) (hK : 0 ≤ K) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) m)
    (hintw : Integrable w m) (D : ℝ → ℂ → ℂ → E)
    (hmeas : ∀ ε z, AEStronglyMeasurable (fun x => D ε x z) m)
    (hcont : ∀ x, r ≤ ‖x - z₀‖ → ContinuousAt (fun p : ℝ × ℂ => D p.1 x p.2) (0, z₀))
    (hbd : ∀ ε x z, r ≤ ‖x - z₀‖ → ‖z - z₀‖ ≤ r / 2 →
      ‖D ε x z‖ ≤ K * (Complex.normSq (x - z) + ε ^ 2) ^ a)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1) (hε : Tendsto εs atTop (𝓝 0))
    {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ x, (if r ≤ ‖x - z₀‖ then w x else 0) • D (εs n) x (zs n) ∂m) atTop
      (𝓝 (∫ x, (if r ≤ ‖x - z₀‖ then w x else 0) • D 0 x z₀ ∂m)) := by
  have hmw : Measurable (fun x => if r ≤ ‖x - z₀‖ then w x else 0) := by
    refine Measurable.ite ?_ hw measurable_const
    exact measurableSet_le measurable_const (by fun_prop)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * K * ((Complex.normSq (x - z₀)) ^ a * w x) + 4 * K * w x) ?_ ?_
    ((hint.const_mul (4 * K)).add (hintw.const_mul (4 * K))) ?_
  · exact Eventually.of_forall fun n => hmw.aestronglyMeasurable.smul (hmeas _ _)
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
    (ge_mem_nhds (lt_min one_pos (half_pos hr))))] with n hn
    refine Eventually.of_forall fun x => ?_
    have h1 := bpz_norm_ite_smul_le (E := E) hw0 (r := r) hK (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) (x := x) (z₀ := z₀)
      (d := D (εs n) x (zs n))
      (fun hx => hbd (εs n) x (zs n) hx (hn.trans (min_le_right _ _)))
    have h2 := bpzSoft_rpow_mul_le_near ha ha1 (hε0 n) (hε1 n) hw0 (x := x)
      (hn.trans (min_le_left _ _))
    nlinarith
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : r ≤ ‖x - z₀‖
    · exact ((hcont x hx).tendsto.comp (hε.prodMk_nhds hz)).const_smul _
    · simp only [ite_eq_right hx, zero_smul]
      exact tendsto_const_nhds

/-- The far part of the first derivative of the softened mass is continuous at `ε = 0` jointly in
the root. -/
theorem bpz_tendsto_softMassDeriv_far {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) m)
    (hintw : Integrable w m) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun n => bpzSoftMassDeriv a (εs n)
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m (zs n)) atTop
      (𝓝 (bpzSoftMassDeriv a 0 (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z₀)) := by
  refine bpz_tendsto_integral_far (K := 4 * a / r) ha ha1 hr (by positivity) hw hw0 hint hintw
    (fun ε x z => bpzSoftDeriv a ε x z)
    (fun ε z => bpzSoftDeriv_aestronglyMeasurable a ε z m) ?_ ?_ hε0 hε1 hε hz
  · intro x hx
    /- Joint continuity in `(ε, z)` where `N > 0`. -/
    have hbase : ContinuousAt (fun p => Complex.normSq (x - p.2) + p.1 ^ 2) ((0), z₀) := by
      fun_prop
    exact (continuousAt_const.mul (hbase.rpow_const (Or.inl (bpzSoft_base_pos_of_le_norm hr hx).ne'))).smul ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_snd)).continuousAt
  · intro ε x z hx hz
    have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hx hz)
    have e : 2 * a / (r / 2) = 4 * a / r := by field_simp; ring
    rwa [e] at h

/-- The far part of the second derivative of the softened mass is continuous at `ε = 0` jointly in
the root. -/
theorem bpz_tendsto_softMassDeriv2_far {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) m)
    (hintw : Integrable w m) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun n => bpzSoftMassDeriv2 a (εs n)
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m (zs n)) atTop
      (𝓝 (bpzSoftMassDeriv2 a 0 (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z₀)) := by
  refine bpz_tendsto_integral_far (K := 4 * (4 * a * (1 - a) + 2 * a) / r ^ 2) ha ha1 hr (by
    have : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    positivity) hw hw0
    hint hintw (fun ε x z => bpzSoftDeriv2 a ε x z)
    (fun ε z => bpzSoftDeriv2_aestronglyMeasurable a ε z m) ?_ ?_ hε0 hε1 hε hz
  · intro x hx
    /- Joint continuity in `(ε, z)` of the second derivative where `N > 0`. -/
    have hbase : ContinuousAt (fun p => Complex.normSq (x - p.2) + p.1 ^ 2) ((0), z₀) := by
      fun_prop
    have hc2 : ContinuousAt
        (fun p => 4 * a * (a - 1) * (Complex.normSq (x - p.2) + p.1 ^ 2) ^ (a - 2))
        ((0), z₀) :=
      continuousAt_const.mul (hbase.rpow_const (Or.inl (bpzSoft_base_pos_of_le_norm hr hx).ne'))
    have hc1 : ContinuousAt
        (fun p => 2 * a * (Complex.normSq (x - p.2) + p.1 ^ 2) ^ (a - 1)) ((0), z₀) :=
      continuousAt_const.mul (hbase.rpow_const (Or.inl (bpzSoft_base_pos_of_le_norm hr hx).ne'))
    have hL : Continuous (fun p : ℝ × ℂ => innerSL ℝ (x - p.2)) :=
      (innerSL ℝ).continuous.comp (continuous_const.sub continuous_snd)
    exact (hc2.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL).continuousAt).add (hc1.smul continuousAt_const)
  · intro ε x z hx hz
    have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr)
      (bpzSoft_half_le_norm_sub hx hz)
    have e : (4 * a * (1 - a) + 2 * a) / (r / 2) ^ 2 =
        4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 := by field_simp; ring
    rwa [e] at h

/-! ### Uniform far bounds for the derivative masses -/

/-- The norm of the far integral of a kernel bounded by `K` times the softened weight is at most
`K` times the softened mass. -/
theorem bpz_norm_integral_far_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a ε r K : ℝ} (hK : 0 ≤ K) {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ}
    (D : ℂ → E)
    (hbd : ∀ x, r ≤ ‖x - z₀‖ → ‖D x‖ ≤ K * (Complex.normSq (x - z) + ε ^ 2) ^ a)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    ‖∫ x, (if r ≤ ‖x - z₀‖ then w x else 0) • D x ∂m‖ ≤
      K * ∫ x, (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ∂m := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hintz.const_mul K) (Eventually.of_forall fun x => ?_)
  exact bpz_norm_ite_smul_le hw0 hK (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a)
    (hbd x)

/-- Uniform far bound for the first derivative mass, for roots within `r / 2` of `z₀`.

The integrability of the softened weight at `z` cannot be dropped: without it `bpzSoftMassReal`
is the junk value `0`, while the derivative mass of the far part may be nonzero. For
`‖z − z₀‖ ≤ 1` and `0 ≤ ε ≤ 1` it follows from `bpzSoft_integrable_near`. -/
theorem norm_bpzSoftMassDeriv_far_le {a ε : ℝ} (ha : 0 < a) {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z - z₀‖ ≤ r / 2)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z‖ ≤
      4 * a / r * bpzSoftMassReal a ε w m z := by
  refine bpz_norm_integral_far_le (by positivity) hw0 (fun x => bpzSoftDeriv a ε x z)
    (fun x hx => ?_) hintz
  have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hx hz)
  have e : 2 * a / (r / 2) = 4 * a / r := by field_simp; ring
  rwa [e] at h

/-- Uniform far bound for the second derivative mass, for roots within `r / 2` of `z₀`.

The integrability of the softened weight at `z` cannot be dropped: without it `bpzSoftMassReal`
is the junk value `0`, while the derivative mass of the far part may be nonzero. For
`‖z − z₀‖ ≤ 1` and `0 ≤ ε ≤ 1` it follows from `bpzSoft_integrable_near`. -/
theorem norm_bpzSoftMassDeriv2_far_le {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv2 a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z‖ ≤
      4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 * bpzSoftMassReal a ε w m z := by
  refine bpz_norm_integral_far_le (by
    have : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    positivity) hw0 (fun x => bpzSoftDeriv2 a ε x z) (fun x hx => ?_) hintz
  have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr)
    (bpzSoft_half_le_norm_sub hx hz)
  have e : (4 * a * (1 - a) + 2 * a) / (r / 2) ^ 2 =
      4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 := by field_simp; ring
  rwa [e] at h

end DOZZ.Proofs

section

/-! # Near/far decomposition of the derivative masses

For a weight `w` and a base point `z₀`, the derivative masses at a root `z` within `r / 2` of `z₀`
split into the contributions of the near weight `1_{|x − z₀| < r} w` and of the far weight
`1_{|x − z₀| ≥ r} w`. The near contributions are controlled by the integrals of
`|x − z|^{2a−1}` and `|x − z|^{2a−2}` against the near weight; the far contributions by the
softened mass. We record the resulting bounds for the differences between the moment fields and
their far parts. -/

open MeasureTheory Filter Topology
open scoped _root_.ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

private local instance bpzMLAAddMonoidBilin :
    AddMonoid (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private local instance bpzMLAAddCommMonoidBilin :
    AddCommMonoid (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private local instance bpzMLAAddCommGroupBilin :
    AddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private local instance bpzMLAModuleBilin :
    Module ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private local instance bpzMLANormedAddCommGroupDual :
    NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance

private local instance bpzMLANormedSpaceDual :
    NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance

/-- Almost every point differs from a root that is not an atom. -/
theorem bpz_ae_ne_of_atom {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0) : ∀ᵐ x ∂m, x ≠ z := by
  rw [ae_iff]; simpa using hz

/-- The near weight `1_{|x − z₀| < r} w`. -/
theorem bpz_measurable_nearPart {w : ℂ → ℝ} (hw : Measurable w) (z₀ : ℂ) (r : ℝ) :
    Measurable (fun x => if ‖x - z₀‖ < r then w x else 0) :=
  Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const) hw
    measurable_const

/-- The far weight `1_{|x − z₀| ≥ r} w`. -/
theorem bpz_measurable_farPart {w : ℂ → ℝ} (hw : Measurable w) (z₀ : ℂ) (r : ℝ) :
    Measurable (fun x => if r ≤ ‖x - z₀‖ then w x else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_id.sub measurable_const).norm) hw
    measurable_const

theorem bpz_nearPart_nonneg {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (z₀ : ℂ) (r : ℝ) (x : ℂ) :
    0 ≤ (if ‖x - z₀‖ < r then w x else 0) := by
  grind

/-! ### Integrability of the integrands -/

/-- Integrability of `v • D_z (|x − z|² + ε²)^a` from that of `v |x − z|^{2a−1}`. -/
theorem bpz_integrable_smul_softDeriv {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {v : ℂ → ℝ}
    (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => v x * ‖x - z‖ ^ (2 * a - 1)) m) :
    Integrable (fun x => v x • bpzSoftDeriv a ε x z) m := by
  refine Integrable.mono' (hint.const_mul (2 * a))
    (bpz_stronglyMeasurable_softDeriv a ε z hv).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_atom hz] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hv0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv_le_uniform ha ha1 hx) (hv0 x)) ?_
  ring

/-- Integrability of `v • D_z² (|x − z|² + ε²)^a` from that of `v |x − z|^{2a−2}`. -/
theorem bpz_integrable_smul_softDeriv2 {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {v : ℂ → ℝ}
    (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => v x * ‖x - z‖ ^ (2 * a - 2)) m) :
    Integrable (fun x => v x • bpzSoftDeriv2 a ε x z) m := by
  refine Integrable.mono' (hint.const_mul (4 * a * (1 - a) + 2 * a))
    (bpz_stronglyMeasurable_softDeriv2 a ε z hv).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_atom hz] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hv0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv2_le_uniform ha ha1 hx) (hv0 x)) ?_
  ring

/-- Integrability of the far part of the first derivative integrand. -/
theorem bpz_integrable_far_smul_softDeriv {a ε : ℝ} (ha : 0 < a) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => (if r ≤ ‖x - z₀‖ then w x else 0) • bpzSoftDeriv a ε x z) m := by
  refine Integrable.mono' (hintz.const_mul (4 * a / r))
    (bpz_stronglyMeasurable_softDeriv a ε z (bpz_measurable_farPart hw z₀ r)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  refine bpz_norm_ite_smul_le (E := ℂ →L[ℝ] ℝ) hw0 (by positivity)
    (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) fun hx => ?_
  have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hx hz)
  have e : 2 * a / (r / 2) = 4 * a / r := by field_simp; ring
  rwa [e] at h

/-- Integrability of the far part of the second derivative integrand. -/
theorem bpz_integrable_far_smul_softDeriv2 {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => (if r ≤ ‖x - z₀‖ then w x else 0) • bpzSoftDeriv2 a ε x z) m := by
  refine Integrable.mono' (hintz.const_mul (4 * (4 * a * (1 - a) + 2 * a) / r ^ 2))
    (bpz_stronglyMeasurable_softDeriv2 a ε z
      (bpz_measurable_farPart hw z₀ r)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  refine bpz_norm_ite_smul_le (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) hw0 (by
    have : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    positivity)
    (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) fun hx => ?_
  have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr)
    (bpzSoft_half_le_norm_sub hx hz)
  have e : (4 * a * (1 - a) + 2 * a) / (r / 2) ^ 2 =
      4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 := by field_simp; ring
  rwa [e] at h

/-! ### The decomposition -/

/-- The first derivative mass is the sum of its near and far parts. -/
theorem bpzSoftMassDeriv_eq_near_add_far {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) (hzm : m {z} = 0)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m)
    (hn : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) m) :
    bpzSoftMassDeriv a ε w m z =
      bpzSoftMassDeriv a ε (fun x => if ‖x - z₀‖ < r then w x else 0) m z +
        bpzSoftMassDeriv a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z := by
  unfold bpzSoftMassDeriv
  rw [← integral_add (bpz_integrable_smul_softDeriv (ε := ε) ha ha1 (bpz_measurable_nearPart hw z₀ r)
    (bpz_nearPart_nonneg hw0 z₀ r) hzm hn) (bpz_integrable_far_smul_softDeriv (ε := ε) ha hw hw0 hr hz hintz)]
  congr 1
  funext x
  rw [← add_smul]
  grind

/-- The near integral of `|x − z|^{2a}` is at most the softened mass. -/
theorem bpz_integral_near_le_softMass {a ε : ℝ} (ha : 0 ≤ a) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ}
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a)) m ∧
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) ∂m ≤
        bpzSoftMassReal a ε w m z := by
  have hpt : ∀ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) ≤
      (Complex.normSq (x - z) + ε ^ 2) ^ a * w x := by
    intro x
    have h1 : ‖x - z‖ ^ (2 * a) ≤ (Complex.normSq (x - z) + ε ^ 2) ^ a := by
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) (bpzSoft_norm_sq_le_base ε x z) ha
    refine le_of_le_of_eq (mul_le_mul (by
      split_ifs
      · exact le_rfl
      · exact hw0 x) h1 (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x)) ?_
    exact mul_comm _ _
  have hnn : ∀ x, 0 ≤ (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) := fun x =>
    mul_nonneg (bpz_nearPart_nonneg hw0 z₀ r x) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a)) m :=
    Integrable.mono' hintz
      ((bpz_measurable_nearPart hw z₀ r).mul
        ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hnn x)]; exact hpt x)
  exact ⟨hint, integral_mono hint hintz hpt⟩

/-! ### Differences between the moment fields and their far parts -/

/-- The first moment field differs from its far part by the near part. -/
theorem bpz_mom1_sub_le {s J u : ℝ} (hs : 0 ≤ s) (hJ : 0 < J) {L Ln Lf : ℂ →L[ℝ] ℝ}
    (hL : L = Ln + Lf) (hu : ‖Ln‖ ≤ u) :
    ‖(-s * J ^ (-s - 1)) • L - (-s * J ^ (-s - 1)) • Lf‖ ≤ s * (J ^ (-s - 1) * u) := by
  have hJs : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  rw [hL, smul_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_nonneg hJs]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hu (mul_nonneg hs hJs)) ?_
  ring

/-- The rank-one bilinear forms of two functionals differ by at most
`‖L − L'‖ (‖L‖ + ‖L'‖)`. -/
theorem bpz_norm_smulRight_sub_le (L L' : ℂ →L[ℝ] ℝ) :
    ‖L.smulRight L - L'.smulRight L'‖ ≤ ‖L - L'‖ * (‖L‖ + ‖L'‖) := by
  conv_lhs => rhs; equals (L - L').smulRight L + L'.smulRight (L - L') =>
    ext h k
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      add_apply]
    ring
  refine le_of_le_of_eq (norm_add_le _ _) ?_
  simp
  ring

/-- The second moment field differs from its far part by terms controlled by the near part. -/
theorem bpz_mom2_sub_le {s J u t v A : ℝ} (hs : 0 ≤ s) (hJ : 0 < J)
    {L Ln Lf : ℂ →L[ℝ] ℝ} {B Bn Bf : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hL : L = Ln + Lf) (hB : B = Bn + Bf) (hu : ‖Ln‖ ≤ u) (hLf : ‖Lf‖ ≤ A * J)
    (hut : u ^ 2 ≤ J * t) (hv : ‖Bn‖ ≤ v) :
    ‖((s * (s + 1) * J ^ (-s - 2)) • L.smulRight L + (-s * J ^ (-s - 1)) • B) -
      ((s * (s + 1) * J ^ (-s - 2)) • Lf.smulRight Lf + (-s * J ^ (-s - 1)) • Bf)‖ ≤
      s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) +
        s * (J ^ (-s - 1) * v) := by
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  have hJ2 : 0 ≤ J ^ (-s - 2) := Real.rpow_nonneg hJ.le _
  have hJ1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  have hc2 : 0 ≤ s * (s + 1) * J ^ (-s - 2) := by
    have : 0 ≤ s + 1 := by linarith
    positivity
  have hLL : ‖L.smulRight L - Lf.smulRight Lf‖ ≤ u * (u + 2 * (A * J)) := by
    refine (bpz_norm_smulRight_sub_le L Lf).trans ?_
    conv_lhs => lhs; rhs; rw [hL, add_sub_cancel_right]
    refine le_of_le_of_eq (b := u * ((u + A * J) + A * J)) ?_ ?_
    · exact mul_le_mul hu (add_le_add (hL ▸ (norm_add_le _ _).trans (add_le_add hu hLf)) hLf) (by positivity) hu0
    ring
  conv_lhs => rhs; equals (s * (s + 1) * J ^ (-s - 2)) • (L.smulRight L - Lf.smulRight Lf) +
    (-s * J ^ (-s - 1)) • Bn =>
    rw [hB, smul_sub, smul_add]
    abel
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc2, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_nonneg hs, abs_of_nonneg hJ1]
  have h1 : s * (s + 1) * J ^ (-s - 2) * ‖L.smulRight L - Lf.smulRight Lf‖ ≤
      s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) := by
    refine le_of_le_of_eq (b := s * (s + 1) * J ^ (-s - 2) * (J * t) +
      2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u)) ?_ ?_
    · trans s * (s + 1) * J ^ (-s - 2) * u ^ 2 +
        2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u)
      · refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hLL hc2) ?_
        ring
      gcongr
    trans s * (s + 1) * (J ^ (-s - 2) * J * t) +
      2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u)
    · ring
    rw [show J ^ (-s - 2) * J = J ^ (-s - 1) by
      conv_lhs => lhs; rhs; equals (-s - 1) - 1 => ring
      exact bpzRpow_pred_mul hJ _]
  have h2 : s * J ^ (-s - 1) * ‖Bn‖ ≤ s * (J ^ (-s - 1) * v) := by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hv (mul_nonneg hs hJ1)) ?_
    ring
  linarith

end DOZZ.Proofs

end

section

/-! # Moment fields and their near/far bounds in expectation

The moment fields `−s I^{−s−1} DI` and `s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I` of a random
measure, with `I` the softened mass of a weight `w` and the derivatives `DI`, `D²I` of the softened
mass of a weight `v`. For `v = w` these are the derivatives of the moment `E[I^{−s}]`; for `v` the
far part of `w` they are the far parts. Given an integrable lower bound `Y` of the mass, the far
parts are dominated by `Y^{−s}`, and the differences between the fields and their far parts are
bounded in expectation by the near-root moments `E[I^{−s−1} ∫ near |x − z|^{2a−1}]` and
`E[I^{−s−1} ∫ near |x − z|^{2a−2}]`. -/

open MeasureTheory Filter Topology
open scoped _root_.ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- The first moment field `−s I^{−s−1} DI`, with `I` the softened mass of `w` and `DI` the first
derivative mass of `v`. -/
def bpzMomField1 (a s ε : ℝ) (w v : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℝ :=
  (-s * bpzSoftMassReal a ε w m z ^ (-s - 1)) • bpzSoftMassDeriv a ε v m z

/-- The second moment field `s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I`. -/
def bpzMomField2 (a s ε : ℝ) (w v : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (s * (s + 1) * bpzSoftMassReal a ε w m z ^ (-s - 2)) •
      (bpzSoftMassDeriv a ε v m z).smulRight (bpzSoftMassDeriv a ε v m z) +
    (-s * bpzSoftMassReal a ε w m z ^ (-s - 1)) • bpzSoftMassDeriv2 a ε v m z

theorem bpz_stronglyMeasurable_momField1 {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) (a s ε : ℝ) {w v : ℂ → ℝ} (hw : Measurable w) (hv : Measurable v)
    (z : ℂ) : StronglyMeasurable (fun ω => bpzMomField1 a s ε w v (M ω) z) := by
  unfold bpzMomField1
  have hI := (bpz_measurable_softMassReal a ε hw z).comp hMm
  have hD := (bpz_stronglyMeasurable_softMassDeriv a ε hv z).comp_measurable hMm
  fun_prop

theorem bpz_stronglyMeasurable_momField2 {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) (a s ε : ℝ) {w v : ℂ → ℝ} (hw : Measurable w) (hv : Measurable v)
    (z : ℂ) : StronglyMeasurable (fun ω => bpzMomField2 a s ε w v (M ω) z) := by
  unfold bpzMomField2
  have hI := (bpz_measurable_softMassReal a ε hw z).comp hMm
  have hD := (bpz_stronglyMeasurable_softMassDeriv a ε hv z).comp_measurable hMm
  have hD2 := (bpz_stronglyMeasurable_softMassDeriv2 a ε hv z).comp_measurable hMm
  have hc : Continuous (fun L : ℂ →L[ℝ] ℝ => L.smulRight L) :=
    (ContinuousLinearMap.smulRightL ℝ ℂ _).continuous₂.comp
      (continuous_id.prodMk continuous_id)
  have hS : StronglyMeasurable (fun ω =>
      (bpzSoftMassDeriv a ε v (M ω) z).smulRight (bpzSoftMassDeriv a ε v (M ω) z)) :=
    hc.comp_stronglyMeasurable hD
  fun_prop

/-- Expectation bounds for the first moment field and its far part. -/
theorem bpz_momField1_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ z : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, M ω {z} = 0 ∧ 0 < Y ω ∧ Y ω ≤ bpzSoftMassReal a ε w (M ω) z ∧
      Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) (M ω))
    (hnear : ∀ᵐ ω ∂P, Integrable
      (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) (M ω))
    {B : ℝ} (hBint : Integrable (fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω) P)
    (hB : ∫ ω, bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω ∂P ≤ B) :
    Integrable (fun ω => bpzMomField1 a s ε w w (M ω) z) P ∧
      Integrable (fun ω => bpzMomField1 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z) P ∧
      ∫ ω, ‖bpzMomField1 a s ε w w (M ω) z - bpzMomField1 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ∂P ≤ s * (2 * a) * B ∧
      ∀ᵐ ω ∂P, ‖bpzMomField1 a s ε w (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ≤
        s * (4 * a / r) * Y ω ^ (-s) := by
  set far : ℂ → ℝ := fun x => if r ≤ ‖x - z₀‖ then w x else 0 with hfar
  set N : Ω → ℝ := fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
    ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω with hN
  have hF := bpz_stronglyMeasurable_momField1 hMm a s ε hw hw z
  have hG := bpz_stronglyMeasurable_momField1 hMm a s ε hw (bpz_measurable_farPart hw z₀ r) z
  have hpath : ∀ᵐ ω ∂P, ‖bpzMomField1 a s ε w far (M ω) z‖ ≤ s * (4 * a / r) * Y ω ^ (-s) ∧
      ‖bpzMomField1 a s ε w w (M ω) z - bpzMomField1 a s ε w far (M ω) z‖ ≤
        s * (2 * a) * N ω := by
    filter_upwards [hgood, hnear] with ω hω hn
    obtain ⟨hzm, hY, hYI, hintz⟩ := hω
    refine ⟨norm_bpzMomentField_le hs hY hYI (by positivity) (norm_bpzSoftMassDeriv_far_le ha hw0 hr hz hintz), ?_⟩
    have h := bpz_mom1_sub_le hs (hY.trans_le hYI) (bpzSoftMassDeriv_eq_near_add_far ha ha1 hw hw0 hr hz hzm hintz hn) (norm_bpzSoftMassDeriv_le_near ha ha1 (bpz_nearPart_nonneg hw0 z₀ r)
      hzm hn)
    refine h.trans (le_of_eq ?_)
    simp only [hN, show -(s + 1) = -s - 1 by ring]
    ring
  refine ⟨?_, Integrable.mono' (hYint.const_mul _) hG.aestronglyMeasurable
    (hpath.mono fun ω h => h.1), ?_, hpath.mono fun ω h => h.1⟩
  · refine Integrable.mono' ((hBint.const_mul (s * (2 * a))).add
      (hYint.const_mul (s * (4 * a / r)))) hF.aestronglyMeasurable ?_
    filter_upwards [hpath] with ω h
    refine le_of_eq_of_le (b := ‖(bpzMomField1 a s ε w w (M ω) z -
      bpzMomField1 a s ε w far (M ω) z) + bpzMomField1 a s ε w far (M ω) z‖) ?_ ?_
    · simp
    exact le_trans (norm_add_le _ _) (add_le_add h.2 h.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (by positivity))
  rw [← integral_const_mul _ _]
  exact integral_mono_ae (Integrable.mono' (hBint.const_mul _) (hF.sub hG).aestronglyMeasurable
    (hpath.mono fun ω h => h.2)).norm (hBint.const_mul _) (hpath.mono fun ω h => h.2)

/-- Expectation bounds for the second moment field and its far part. -/
theorem bpz_momField2_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ z : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, M ω {z} = 0 ∧ 0 < Y ω ∧ Y ω ≤ bpzSoftMassReal a ε w (M ω) z ∧
      Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) (M ω))
    (hnear1 : ∀ᵐ ω ∂P, Integrable
      (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) (M ω))
    (hnear2 : ∀ᵐ ω ∂P, Integrable
      (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2)) (M ω))
    {B₁ B₂ : ℝ} (hB1int : Integrable (fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω) P)
    (hB1 : ∫ ω, bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω ∂P ≤ B₁)
    (hB2int : Integrable (fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω) P)
    (hB2 : ∫ ω, bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω ∂P ≤ B₂) :
    Integrable (fun ω => bpzMomField2 a s ε w w (M ω) z) P ∧
      Integrable (fun ω => bpzMomField2 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z) P ∧
      ∫ ω, ‖bpzMomField2 a s ε w w (M ω) z - bpzMomField2 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ∂P ≤
        (4 * a ^ 2 * s * (s + 1) + s * (4 * a * (1 - a) + 2 * a)) * B₂ +
          16 * a ^ 2 * s * (s + 1) / r * B₁ ∧
      ∀ᵐ ω ∂P, ‖bpzMomField2 a s ε w (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ≤
        (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * (4 * a * (1 - a) + 2 * a) / r ^ 2)) *
          Y ω ^ (-s) := by
  set far : ℂ → ℝ := fun x => if r ≤ ‖x - z₀‖ then w x else 0 with hfar
  set K₂ : ℝ := 4 * a * (1 - a) + 2 * a with hK₂
  have hK₂0 : 0 ≤ K₂ := by
    have : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    positivity
  set N₁ : Ω → ℝ := fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
    ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω with hN₁
  set N₂ : Ω → ℝ := fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
    ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω with hN₂
  have hF := bpz_stronglyMeasurable_momField2 hMm a s ε hw hw z
  have hG := bpz_stronglyMeasurable_momField2 hMm a s ε hw (bpz_measurable_farPart hw z₀ r) z
  have hpath : ∀ᵐ ω ∂P, ‖bpzMomField2 a s ε w far (M ω) z‖ ≤
        (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * K₂ / r ^ 2)) * Y ω ^ (-s) ∧
      ‖bpzMomField2 a s ε w w (M ω) z - bpzMomField2 a s ε w far (M ω) z‖ ≤
        (4 * a ^ 2 * s * (s + 1) + s * K₂) * N₂ ω + 16 * a ^ 2 * s * (s + 1) / r * N₁ ω := by
    filter_upwards [hgood, hnear1, hnear2] with ω hω hn1 hn2
    obtain ⟨hzm, hY, hYI, hintz⟩ := hω
    have hJ : 0 < bpzSoftMassReal a ε w (M ω) z := hY.trans_le hYI
    have hDf : ‖bpzSoftMassDeriv a ε far (M ω) z‖ ≤ 4 * a / r * bpzSoftMassReal a ε w (M ω) z :=
      norm_bpzSoftMassDeriv_far_le ha hw0 hr hz hintz
    refine ⟨norm_bpzMomentField2_le hs hY hYI (by positivity) hDf (norm_bpzSoftMassDeriv2_far_le ha ha1 hw0 hr hz hintz), ?_⟩
    have hdec := bpzSoftMassDeriv_eq_near_add_far (ε := ε) ha ha1 hw hw0 hr hz hzm hintz hn1
    /- The second derivative mass is the sum of its near and far parts. -/
    have hdec2 :
        bpzSoftMassDeriv2 a ε w (M ω) z =
          bpzSoftMassDeriv2 a ε (fun x => if ‖x - z₀‖ < r then w x else 0) (M ω) z +
            bpzSoftMassDeriv2 a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z := by
      unfold bpzSoftMassDeriv2
      rw [← integral_add (bpz_integrable_smul_softDeriv2 (ε := ε) ha ha1 (bpz_measurable_nearPart hw z₀ r)
        (bpz_nearPart_nonneg hw0 z₀ r) hzm hn2) (bpz_integrable_far_smul_softDeriv2 (ε := ε) ha ha1 hw hw0 hr hz hintz)]
      congr 1
      funext x
      rw [← add_smul]
      grind
    have hDn := norm_bpzSoftMassDeriv_le_near (ε := ε) ha ha1 (bpz_nearPart_nonneg hw0 z₀ r)
      hzm hn1
    have hD2n := norm_bpzSoftMassDeriv2_le_near (ε := ε) ha ha1 (bpz_nearPart_nonneg hw0 z₀ r)
      hzm hn2
    obtain ⟨h0int, h0le⟩ := bpz_integral_near_le_softMass (z₀ := z₀) (r := r) ha.le hw
      hw0 hintz
    have hCS := bpz_near_cauchySchwarz (bpz_measurable_nearPart hw z₀ r)
      (bpz_nearPart_nonneg hw0 z₀ r) hzm h0int hn2
    set n₁ := ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω with hn₁
    set n₂ := ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω with hn₂
    have hn₂0 : 0 ≤ n₂ := integral_nonneg fun x =>
      mul_nonneg (bpz_nearPart_nonneg hw0 z₀ r x) (Real.rpow_nonneg (norm_nonneg _) _)
    have hut : (2 * a * n₁) ^ 2 ≤ bpzSoftMassReal a ε w (M ω) z * (4 * a ^ 2 * n₂) := by
      refine le_of_eq_of_le (b := 4 * a ^ 2 * n₁ ^ 2) ?_ ?_
      · ring
      refine le_trans (mul_le_mul_of_nonneg_left hCS (by positivity)) ?_
      refine le_of_le_of_eq (b := 4 * a ^ 2 * (bpzSoftMassReal a ε w (M ω) z * n₂)) ?_ ?_
      · gcongr
      ring
    have h := bpz_mom2_sub_le hs hJ hdec hdec2 hDn hDf hut hD2n
    refine h.trans (le_of_eq ?_)
    simp only [hN₁, hN₂, hK₂, ← hn₁, ← hn₂, show -(s + 1) = -s - 1 by ring]
    field_simp
    ring
  have hGint : Integrable (fun ω => bpzMomField2 a s ε w far (M ω) z) P :=
    Integrable.mono' (hYint.const_mul _) hG.aestronglyMeasurable
      (hpath.mono fun ω h => h.1)
  have hbint : Integrable (fun ω => (4 * a ^ 2 * s * (s + 1) + s * K₂) * N₂ ω +
      16 * a ^ 2 * s * (s + 1) / r * N₁ ω) P :=
    (hB2int.const_mul _).add (hB1int.const_mul _)
  have hFint : Integrable (fun ω => bpzMomField2 a s ε w w (M ω) z) P := by
    refine Integrable.mono' (hbint.add (hYint.const_mul
      (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * K₂ / r ^ 2)))) hF.aestronglyMeasurable ?_
    filter_upwards [hpath] with ω h
    refine le_of_eq_of_le (b := ‖(bpzMomField2 a s ε w w (M ω) z -
      bpzMomField2 a s ε w far (M ω) z) + bpzMomField2 a s ε w far (M ω) z‖) ?_ ?_
    · rw [sub_add_cancel]
    exact le_trans (norm_add_le _ _) (add_le_add h.2 h.1)
  refine ⟨hFint, hGint, ?_, hpath.mono fun ω h => h.1⟩
  have hc1 : 0 ≤ 4 * a ^ 2 * s * (s + 1) + s * K₂ := by positivity
  have hc2 : 0 ≤ 16 * a ^ 2 * s * (s + 1) / r := by positivity
  refine le_trans (integral_mono_ae (Integrable.mono' hbint (hF.sub hG).aestronglyMeasurable (hpath.mono fun ω h => h.2)).norm hbint (hpath.mono fun ω h => h.2)) ?_
  rw [integral_add (hB2int.const_mul _) (hB1int.const_mul _), integral_const_mul,
    integral_const_mul]
  gcongr

end DOZZ.Proofs

end

section

/-! # Ingredients for the limits of the moment fields

* the almost sure properties of the GMC measure used at a regular root `z₀`;
* an integrable lower bound `Y = c M(B)` of the softened mass, uniform in bounded roots and in the
  softening, with `B` a fixed ball far from the roots;
* the real form of the near-root expectation bound, for roots near `z₀`;
* dominated convergence of the expectations of the zeroth moment and of the far parts of the
  moment fields along `(εₙ, zₙ) → (0, z₀)`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- An integrable lower bound of the softened mass, uniform in bounded roots and in the
softening. -/
theorem bpz_farBall_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) {R : ℝ} (hR : 0 ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧ Integrable (Y · ^ (-s)) P ∧
      ∀ ω (z : ℂ), ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) →
        Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := by
  obtain ⟨c, hc, hcle⟩ := bpzMass_ge_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) R hR
  have hBm : Measurable fun ω => M ω (bpzFarBall R) :=
    (Measure.measurable_coe (bpzFarBall_measurableSet R)).comp hMm
  refine ⟨fun ω => c * (M ω _).toReal, hBm.ennreal_toReal.const_mul c, ?_, ?_, ?_⟩
  · -- positivity: the far ball has positive finite mass almost surely
    have h1 := bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 1 zero_le_one
    have hfin := ae_lt_top' (hBm.pow_const (-1 : ℝ)).aemeasurable h1.ne
    filter_upwards [hfin] with ω hω
    have hne : M ω (bpzFarBall R) ≠ 0 := by
      intro h0
      rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
      exact lt_irrefl _ hω
    have hlt : M ω (bpzFarBall R) ≠ ⊤ := by
      have := hM.1 ω
      exact measure_ne_top _ _
    exact mul_pos hc (ENNReal.toReal_pos hne hlt)
  · -- integrability of `Y^{-s}`
    have hs1 := bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 1 zero_le_one
    have hY : Measurable fun ω => (c * (M ω (bpzFarBall R)).toReal) ^ (-s) :=
      (hBm.ennreal_toReal.const_mul c).pow_const _
    refine ⟨hY.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω =>
      Real.rpow_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg) _)]
    have heq : (fun ω => ENNReal.ofReal ((c * (M ω (bpzFarBall R)).toReal) ^ (-s))) =ᵐ[P]
        (ENNReal.ofReal (c ^ (-s)) * M · (bpzFarBall R) ^ (-s)) := by
      filter_upwards [(ae_lt_top' (hBm.pow_const (-1 : ℝ)).aemeasurable hs1.ne)] with ω hω
      have hne : M ω (bpzFarBall R) ≠ 0 := by
        intro h0
        rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
        exact lt_irrefl _ hω
      have hlt : M ω (bpzFarBall R) ≠ ⊤ := by
        have := hM.1 ω
        exact measure_ne_top _ _
      have ht : 0 < (M ω (bpzFarBall R)).toReal := ENNReal.toReal_pos hne hlt
      rw [Real.mul_rpow hc.le ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
        ← ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_toReal hlt]
    rw [lintegral_congr_ae heq, lintegral_const_mul _ (hBm.pow_const _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R s hs)
  · intro ω z hz ε hε0 hε1 hint
    have hb : bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ≠ ⊤ := hint.lintegral_lt_top.ne
    have h := ENNReal.toReal_mono hb (hcle z hz ε hε0 hε1 _)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← bpzSoftI_eq_toReal] at h
    exact h

/-- The real form of the near-root expectation bound, for roots near a regular root `z₀`. -/
theorem bpz_near_real_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ} (hz0 : z₀ ≠ 0)
    (hz1 : z₀ ≠ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : ℂ,
      ‖z - z₀‖ ≤ r / 2 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ β : ℝ, -2 < β →
        Integrable (fun ω => bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (M ω) z ^ (-(s + 1)) * ∫ x, (if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x
            else 0) * ‖x - z‖ ^ β ∂M ω) P ∧
        ∫ ω, bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-(s + 1)) *
          ∫ x, (if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) * ‖x - z‖ ^ β ∂M ω
            ∂P ≤ C * (2 * Real.pi * (2 * r) ^ (β + 2) / (β + 2)) ∧
        ∀ᵐ ω ∂P, Integrable (fun x => (if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x
          else 0) * ‖x - z‖ ^ β) (M ω) := by
  obtain ⟨r₁, hr₁, C, hC0, hC⟩ := bpz_near_expect_bound (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) P X hX hγ hγ2 M hM (p := s + 1) (by linarith) hz0 hz1
  refine ⟨min r₁ (min ‖z₀‖ ‖z₀ - 1‖), lt_min hr₁ (lt_min (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))), C, hC0,
    fun r hr hrr z hz ε hε0 hε1 β hβ => ?_⟩
  have hr0 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hzne1 : z ≠ 1 := by
    intro h
    rw [h, norm_sub_rev] at hz
    linarith
  have hB := hC r hr (hrr.trans (min_le_left _ _)) z hz ε hε0 hε1 β hβ
  refine bpz_real_bound_of_lintegral P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hε0 hε1 ?_ hzne1
    ((measurable_bpzNearWeight z₀ r).mul ((measurable_id.sub measurable_const).norm.pow_const _)) (fun x =>
      mul_nonneg (by
          unfold bpzNearWeight; split_ifs
          · exact bpzBaseWeight_nonneg x
          · exact le_rfl) (Real.rpow_nonneg (norm_nonneg _) _)) (mul_nonneg hC0 (by
      have : 0 < β + 2 := by linarith
      positivity)) hB
  intro h
  rw [h, zero_sub, norm_neg] at hz
  linarith

/-- A small radius making `K (2r)^p` small. -/
theorem bpz_exists_small_radius {K p r₁ η : ℝ} (hp : 0 < p) (hr₁ : 0 < r₁) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ K * (2 * r) ^ p ≤ η := by
  obtain ⟨r, hr1, hr2⟩ := ((Tendsto.eventually (by
    have h2 : Tendsto (2 * ·) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (2 * ·) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := (h2.rpow_const_nhds_zero hp).const_mul K
    rwa [mul_zero] at this) (gt_mem_nhds hη)).and (Ioc_mem_nhdsGT hr₁)).exists
  grind

/-! ### Dominated convergence for the zeroth moment and for the far parts -/

/-- The almost sure data used in the dominated convergence arguments. -/
theorem bpz_tendsto_mom0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ}
    {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable w (M ω) ∧
      Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) (M ω) ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Y ω ≤ bpzSoftMassReal a ε w (M ω) z)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1) (hε : Tendsto εs atTop (𝓝 0))
    {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzSoftMassReal a (εs n) w (M ω) (zs n) ^ (-s) ∂P) atTop
      (𝓝 (∫ ω, bpzSoftMassReal a 0 w (M ω) z₀ ^ (-s) ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hYint ?_
  · exact Eventually.of_forall fun n =>
      (((bpz_measurable_softMassReal a _ hw _).comp hMm).pow_const _).aestronglyMeasurable
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually (ge_mem_nhds one_pos))] with n hn
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, -, -, hlow⟩ := hω
    have hYI := hlow _ hn _ (hε0 n) (hε1 n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY.le.trans hYI) _)]
    exact bpzRpow_neg_le hs hY hYI
  · filter_upwards [hgood] with ω hω
    obtain ⟨hY, hintw, hint, hlow⟩ := hω
    exact (bpz_tendsto_softMassReal ha ha1 hw hw0 hint hintw hε0 hε1 hε hz).rpow_const (Or.inl (hY.trans_le (hlow z₀ (by simp) 0 le_rfl zero_le_one)).ne')

/-- Dominated convergence for the far part of the first moment field. -/
theorem bpz_tendsto_momField1_far {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable w (M ω) ∧
      Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) (M ω) ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Y ω ≤ bpzSoftMassReal a ε w (M ω) z)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1) (hε : Tendsto εs atTop (𝓝 0))
    {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzMomField1 a s (εs n) w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) (zs n) ∂P) atTop
      (𝓝 (∫ ω, bpzMomField1 a s 0 w (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z₀ ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (s * (4 * a / r) * Y · ^ (-s)) ?_ ?_ (hYint.const_mul _) ?_
  · exact Eventually.of_forall fun n => (bpz_stronglyMeasurable_momField1 hMm a s _ hw
      (bpz_measurable_farPart hw z₀ r) _).aestronglyMeasurable
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
    (ge_mem_nhds (lt_min one_pos (half_pos hr))))] with n hn
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, hintw, hint, hlow⟩ := hω
    have hz1 := hn.trans (min_le_left _ _)
    exact norm_bpzMomentField_le hs hY (hlow _ hz1 _ (hε0 n) (hε1 n)) (by positivity) (norm_bpzSoftMassDeriv_far_le ha hw0 hr (hn.trans (min_le_right _ _)) (bpzSoft_integrable_near ha ha1 (hε0 n) (hε1 n) hw hw0 hint hintw hz1))
  · filter_upwards [hgood] with ω hω
    obtain ⟨hY, hintw, hint, hlow⟩ := hω
    exact (tendsto_const_nhds.mul ((bpz_tendsto_softMassReal ha ha1 hw hw0 hint hintw hε0 hε1 hε hz).rpow_const (Or.inl (hY.trans_le (hlow z₀ (by simp) 0 le_rfl zero_le_one)).ne'))).smul (bpz_tendsto_softMassDeriv_far ha ha1 hw hw0 hint hintw hε0 hε1 hε hz hr)

/-- Dominated convergence for the far part of the second moment field. -/
theorem bpz_tendsto_momField2_far {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, 0 < Y ω ∧ Integrable w (M ω) ∧
      Integrable (fun x => Complex.normSq (x - z₀) ^ a * w x) (M ω) ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Y ω ≤ bpzSoftMassReal a ε w (M ω) z)
    {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1) (hε : Tendsto εs atTop (𝓝 0))
    {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzMomField2 a s (εs n) w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) (zs n) ∂P) atTop
      (𝓝 (∫ ω, bpzMomField2 a s 0 w (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z₀ ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * (4 * a * (1 - a) + 2 * a) / r ^ 2)) *
      Y ω ^ (-s)) ?_ ?_ (hYint.const_mul _) ?_
  · exact Eventually.of_forall fun n => (bpz_stronglyMeasurable_momField2 hMm a s _ hw
      (bpz_measurable_farPart hw z₀ r) _).aestronglyMeasurable
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
    (ge_mem_nhds (lt_min one_pos (half_pos hr))))] with n hn
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, hintw, hint, hlow⟩ := hω
    have hz1 := hn.trans (min_le_left _ _)
    have hz2 := hn.trans (min_le_right _ _)
    have hintz := bpzSoft_integrable_near ha ha1 (hε0 n) (hε1 n) hw hw0 hint hintw hz1
    exact norm_bpzMomentField2_le hs hY (hlow _ hz1 _ (hε0 n) (hε1 n)) (by positivity) (norm_bpzSoftMassDeriv_far_le ha hw0 hr hz2 hintz) (norm_bpzSoftMassDeriv2_far_le ha ha1 hw0 hr hz2 hintz)
  · filter_upwards [hgood] with ω hω
    obtain ⟨hY, hintw, hint, hlow⟩ := hω
    have hI := bpz_tendsto_softMassReal ha ha1 hw hw0 hint hintw hε0 hε1 hε hz
    have hpos :=
      hY.trans_le (hlow z₀ (by simp) 0 le_rfl zero_le_one)
    exact ((tendsto_const_nhds.mul (hI.rpow_const (Or.inl hpos.ne'))).smul
      ((((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp
        (continuous_id.prodMk continuous_id)).tendsto _).comp (bpz_tendsto_softMassDeriv_far ha ha1 hw hw0 hint hintw hε0 hε1 hε hz hr))).add
      ((tendsto_const_nhds.mul (hI.rpow_const (Or.inl hpos.ne'))).smul (bpz_tendsto_softMassDeriv2_far ha ha1 hw hw0 hint hintw hε0 hε1 hε hz hr))

end DOZZ.Proofs

end
