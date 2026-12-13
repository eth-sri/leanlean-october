/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardCombR

@[expose] public noncomputable section

section

/-! # Wirtinger combinations of the moment fields

Let `a = γχ/2`, let `w` be the base weight, `k = bpzSoftWeight … 0 z = |x − z|^{2a} w` the
degenerate four-point weight and `I = ∫ k dM` the four-point mass. Almost surely the chaos measure
has no atom at `z`, the singular weight `(1 + |x − z|^{-2}) k` is integrable and `I > 0`. Then the
two moment fields `−s I^{−s−1} DI` and `s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I` of the softened
mass at `ε = 0` are bounded by multiples of `I^{−(s+1)} ∫ (1 + |x − z|^{-2}) k dM`, which is
integrable. Their Wirtinger combinations are the meromorphic moments `E₁`, `D₁`, `D₂` of
`bpzMomE1`, `bpzMomD1`, `bpzMomD2`:

* `bpz_wirtL_momField1_zero`: `∂ E[−s I^{−s−1} DI] = −s a E₁`;
* `bpz_wirt2L_momField2_zero`: `∂² E[s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I]
  = s(s+1) a² D₂ − s a (a − 1) D₁`.

The pathwise estimates use `|∫ k/(z − x)| ≤ ∫ w |x − z|^{2a−1}` together with the Cauchy–Schwarz
inequality `(∫ w t^{2a−1})² ≤ (∫ w t^{2a}) (∫ w t^{2a−2})`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-! ### Pointwise comparisons off the root -/

/-- Elementary inequality behind `t^{-1} ≤ 1 + t^{-2}`. -/
theorem bpzWM_aux_ineq {u v : ℝ} (hu : 0 ≤ u) : u * v ≤ (1 + v ^ 2) * u := by
  have h := mul_nonneg hu (sq_nonneg (v - 1 / 2))
  linarith

/-- Off the root, `w |x − z|^{2a−1} ≤ (1 + |x − z|^{-2}) k` for `k = |x − z|^{2a} w`. -/
theorem bpzWM_w1_le {a : ℝ} {w k : ℂ → ℝ} {z : ℂ} (hw0 : ∀ x, 0 ≤ w x)
    (hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x) {x : ℂ} (hx : x ≠ z) :
    w x * ‖x - z‖ ^ (2 * a - 1) ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x := by
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [hk]
  conv_lhs => rhs; rw [Real.rpow_sub_one ht.ne', div_eq_mul_inv]
  conv_rhs => lhs; rhs; equals (‖x - z‖⁻¹) ^ 2 => simp
  refine le_of_eq_of_le ?_ (bpzWM_aux_ineq (mul_nonneg (Real.rpow_nonneg ht.le _) (hw0 x)))
  ring

/-- Off the root, `w |x − z|^{2a−2} = |x − z|^{-2} k` for `k = |x − z|^{2a} w`. -/
theorem bpzWM_w2_eq {a : ℝ} {w k : ℂ → ℝ} {z : ℂ} (hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x)
    {x : ℂ} (hx : x ≠ z) : w x * ‖x - z‖ ^ (2 * a - 2) = ‖x - z‖ ^ (-2 : ℝ) * k x := by
  rw [hk, show 2 * a - 2 = 2 * a + (-2) by ring, Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  ring

/-- The root weight `k = |x − z|^{2a} w` is nonnegative. -/
theorem bpzWM_k_nonneg {a : ℝ} {w k : ℂ → ℝ} {z : ℂ} (hw0 : ∀ x, 0 ≤ w x)
    (hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x) (x : ℂ) : 0 ≤ k x := by
  rw [hk x]
  bound

/-- The hypotheses of the pathwise estimates: `a ∈ (0, 1]`, a nonnegative measurable weight `w`,
the root weight `k = |x − z|^{2a} w`, and a measure `m` without atom at `z` for which the singular
weight `(1 + |x − z|^{-2}) k` is integrable. -/
structure BPZWMData (a : ℝ) (w k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : Prop where
  ha : 0 < a
  ha1 : a ≤ 1
  hw : Measurable w
  hw0 : ∀ x, 0 ≤ w x
  hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x
  hz : m {z} = 0
  hg : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m

/-! ### Integrability of the near-root integrands -/

variable {a : ℝ} {w k : ℂ → ℝ} {m : Measure ℂ} {z : ℂ}

/-- `w |x − z|^{2a−1}` is integrable. -/
theorem bpzWM_integrable_w1 (H : BPZWMData a w k m z) :
    Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) m := by
  refine H.hg.mono' (H.hw.mul
    ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (H.hw0 x) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact bpzWM_w1_le H.hw0 H.hk hx

/-- `w |x − z|^{2a−2}` is integrable. -/
theorem bpzWM_integrable_w2 (H : BPZWMData a w k m z) :
    Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m := by
  refine H.hg.mono' (H.hw.mul
    ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (H.hw0 x) (Real.rpow_nonneg (norm_nonneg _) _)),
    bpzWM_w2_eq H.hk hx]
  have hk0 := bpzWM_k_nonneg H.hw0 H.hk x
  bound

/-- The root weight `k = |x − z|^{2a} w` is measurable. -/
theorem bpzWM_measurable_k (H : BPZWMData a w k m z) : Measurable k := by
  exact funext H.hk ▸ ((measurable_id.sub measurable_const).norm.pow_const _).mul H.hw

/-- `k = w |x − z|^{2a}` is integrable. -/
theorem bpzWM_integrable_k (H : BPZWMData a w k m z) : Integrable k m := by
  refine H.hg.mono' (bpzWM_measurable_k H).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hk0 := bpzWM_k_nonneg H.hw0 H.hk x
  rw [Real.norm_of_nonneg hk0]
  refine le_of_le_of_eq (b := k x + ‖x - z‖ ^ (-2 : ℝ) * k x) ?_ ?_
  · exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hk0)
  ring

/-- `w |x − z|^{2a} = k`. -/
theorem bpzWM_w0_eq (H : BPZWMData a w k m z) (x : ℂ) : w x * ‖x - z‖ ^ (2 * a) = k x := by
  rw [H.hk, mul_comm]

/-! ### Comparison of the near-root integrals with the singular mass -/

/-- `∫ w |x − z|^{2a−2} ≤ ∫ (1 + |x − z|^{-2}) k`. -/
theorem bpzWM_n2_le (H : BPZWMData a w k m z) :
    ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m ≤ ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := by
  refine integral_mono_ae (bpzWM_integrable_w2 H) H.hg ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  rw [bpzWM_w2_eq H.hk hx]
  have hk0 := bpzWM_k_nonneg H.hw0 H.hk x
  bound

/-- The softened mass at `ε = 0` is `∫ k`. -/
theorem bpzWM_softMassReal_eq (H : BPZWMData a w k m z) :
    bpzSoftMassReal a 0 w m z = ∫ x, k x ∂m := by
  unfold bpzSoftMassReal
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (Complex.normSq (x - z) + 0 ^ 2) ^ a * w x = k x
  conv_lhs => lhs; lhs; rhs; norm_num
  rw [add_zero, bpz_normSq_rpow_eq, H.hk x]

/-- Cauchy–Schwarz: `(∫ w t^{2a−1})² ≤ I ∫ w t^{2a−2}`, with `I = ∫ k`. -/
theorem bpzWM_cauchySchwarz (H : BPZWMData a w k m z) :
    (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2 ≤
      (∫ x, k x ∂m) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  have h := bpz_near_cauchySchwarz H.hw H.hw0 H.hz ((bpzWM_integrable_k H).congr (Eventually.of_forall fun x => (bpzWM_w0_eq H x).symm))
    (bpzWM_integrable_w2 H)
  rwa [integral_congr_ae (Eventually.of_forall (bpzWM_w0_eq H))] at h

/-! ### Pathwise bounds on the derivative masses -/

/-- The first derivative mass is bounded by `2a ∫ w t^{2a−1}`. -/
theorem bpzWM_norm_deriv_le (H : BPZWMData a w k m z) :
    ‖bpzSoftMassDeriv a 0 w m z‖ ≤ 2 * a * ∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m :=
  norm_bpzSoftMassDeriv_le_near H.ha H.ha1 H.hw0 H.hz (bpzWM_integrable_w1 H)

/-- The square of the first derivative mass is bounded by `4a² I ∫ (1 + t^{-2}) k`. -/
theorem bpzWM_norm_deriv_sq_le (H : BPZWMData a w k m z) :
    ‖bpzSoftMassDeriv a 0 w m z‖ ^ 2 ≤
      4 * a ^ 2 * ((∫ x, k x ∂m) * ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m) := by
  have hcs := bpzWM_cauchySchwarz H
  have hn2 := bpzWM_n2_le H
  /- The mass `∫ k` is nonnegative. -/
  have hI : 0 ≤ ∫ x, k x ∂m := integral_nonneg (bpzWM_k_nonneg H.hw0 H.hk)
  trans 4 * a ^ 2 * (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2
  · refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) (bpzWM_norm_deriv_le H) 2) ?_
    ring
  trans 4 * a ^ 2 * ((∫ x, k x ∂m) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m)
  · gcongr
  gcongr

/-! ### Pathwise bounds on the moment fields -/

/-- The second moment field is bounded by `C · I^{-(s+1)} ∫ (1 + t^{-2}) k`. -/
theorem bpzWM_norm_momField2_le (H : BPZWMData a w k m z) {s : ℝ} (hs : 0 ≤ s)
    (hI : 0 < ∫ x, k x ∂m) :
    ‖bpzMomField2 a s 0 w w m z‖ ≤
      (4 * a ^ 2 * s * (s + 1) + s * (4 * a * (1 - a) + 2 * a)) *
        ((∫ x, k x ∂m) ^ (-(s + 1)) * ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m) := by
  unfold bpzMomField2
  rw [bpzWM_softMassReal_eq H]
  have hDD := bpzWM_norm_deriv_sq_le H
  /- The second derivative mass is bounded by `(4a(1 − a) + 2a) ∫ (1 + t^{-2}) k`. -/
  have hD2 :
      ‖bpzSoftMassDeriv2 a 0 w m z‖ ≤
        (4 * a * (1 - a) + 2 * a) * ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := (norm_bpzSoftMassDeriv2_le_near H.ha H.ha1 H.hw0 H.hz
    (bpzWM_integrable_w2 H)).trans (mul_le_mul_of_nonneg_left (bpzWM_n2_le H) (by
    have := sub_nonneg.mpr H.ha1
    have := H.ha
    positivity))
  set I : ℝ := ∫ x, k x ∂m with hIdef
  set G : ℝ := ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m with hGdef
  set D : ℂ →L[ℝ] ℝ := bpzSoftMassDeriv a 0 w m z with hD
  set D2 : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := bpzSoftMassDeriv2 a 0 w m z with hD2def
  have h1 : 0 ≤ I ^ (-s - 1) := Real.rpow_nonneg hI.le _
  have h2 : 0 ≤ I ^ (-s - 2) := Real.rpow_nonneg hI.le _
  have hc : 0 ≤ s * (s + 1) * I ^ (-s - 2) := mul_nonneg (mul_nonneg hs (by linarith)) h2
  have hDD' : ‖D‖ * ‖D‖ ≤ 4 * a ^ 2 * (I * G) := by rw [← sq]; exact hDD
  conv_rhs => rhs; lhs; rhs; equals -s - 1 => ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_nonneg h1, ContinuousLinearMap.norm_smulRight_apply]
  refine le_of_le_of_eq (add_le_add (mul_le_mul_of_nonneg_left hDD' hc)
    (mul_le_mul_of_nonneg_left hD2 (mul_nonneg hs h1))) ?_
  rw [← show I ^ (-s - 2) * I = I ^ (-s - 1) by
    have := bpzRpow_pred_mul hI (-s - 1)
    rwa [show -s - 1 - 1 = -s - 2 by ring] at this]; ring

/-! ### Pathwise Wirtinger identities -/

/-- `|x − z|^{2a} w = k`, in the form produced by the Wirtinger computations. -/
theorem bpzWM_normSq_eq (H : BPZWMData a w k m z) (x : ℂ) :
    Complex.normSq (x - z) ^ a * w x = k x := by
  rw [H.hk, bpz_normSq_rpow_eq]

/-- The Wirtinger combination of the first derivative mass is `a ∫ k/(z − x)`. -/
theorem bpzWM_wirtL_deriv (H : BPZWMData a w k m z) :
    bpzWirtL (bpzSoftMassDeriv a 0 w m z) = a * ∫ x, k x / (z - x) ∂m := by
  simp [show bpzWirtL (bpzSoftMassDeriv a 0 w m z) =
      a * ∫ x, (Complex.normSq (x - z) ^ a * w x : ℝ) / (z - x) ∂m by
      unfold bpzSoftMassDeriv
      rw [← ContinuousLinearMap.integral_comp_comm bpzWirtL
        (bpz_integrable_softDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
      rw [map_smul, Complex.real_smul, bpzWirtL_apply, bpzSoftDeriv_wirtinger_zero a hx]
      push_cast
      ring,
    bpzWM_normSq_eq H]

/-- The second Wirtinger combination of the second derivative mass is `a (a − 1) ∫ k/(z − x)²`. -/
theorem bpzWM_wirt2L_deriv2 (H : BPZWMData a w k m z) :
    bpzWirt2L (bpzSoftMassDeriv2 a 0 w m z) =
      (a * (a - 1) : ℝ) * ∫ x, k x / (z - x) ^ 2 ∂m := by
  /- At `ε = 0` the second Wirtinger combination of the second derivative mass is the meromorphic
integral `a (a − 1) ∫ |x − z|^{2a} w(x) / (z − x)² dm(x)`. -/
  have bpzWirt2L_softMassDeriv2_zero :
      bpzWirt2L (bpzSoftMassDeriv2 a 0 w m z) =
        ((a * (a - 1) : ℝ) : ℂ) *
          ∫ x, ((Complex.normSq (x - z) ^ a * w x : ℝ) : ℂ) / (z - x) ^ 2 ∂m := by
    unfold bpzSoftMassDeriv2
    rw [← ContinuousLinearMap.integral_comp_comm bpzWirt2L
      (bpz_integrable_softDeriv2_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
    have hw2 := bpzSoftDeriv2_wirtinger_zero a hx
    rw [map_smul, Complex.real_smul, bpzWirt2L_apply, bpzSoftDeriv2_symm a 0 x z Complex.I 1]
    push_cast at hw2 ⊢
    linear_combination (w x : ℂ) * hw2
  simp [bpzWirt2L_softMassDeriv2_zero,
    bpzWM_normSq_eq H]

/-- The Wirtinger combination of the first moment field. -/
theorem bpzWM_wirtL_momField1 (H : BPZWMData a w k m z) (s : ℝ) :
    bpzWirtL (bpzMomField1 a s 0 w w m z) = -((s * a : ℝ) : ℂ) *
      ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) * ∫ x, ((k x : ℝ) : ℂ) / (z - x) ∂m) := by
  unfold bpzMomField1
  simp only [map_smul, Complex.real_smul, bpzWM_wirtL_deriv H, bpzWM_softMassReal_eq H,
    Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- The second Wirtinger combination of the second moment field. -/
theorem bpzWM_wirt2L_momField2 (H : BPZWMData a w k m z) (s : ℝ) :
    bpzWirt2L (bpzMomField2 a s 0 w w m z) =
      ((s * (s + 1) * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 2) : ℝ) : ℂ) *
        (∫ x, ((k x : ℝ) : ℂ) / (z - x) ∂m) ^ 2) -
      ((s * a * (a - 1) : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
        ∫ x, ((k x : ℝ) : ℂ) / (z - x) ^ 2 ∂m) := by
  simp only [bpzMomField2, map_add, map_smul, Complex.real_smul, bpzWirt2L_smulRight,
    bpzWM_wirtL_deriv H, bpzWM_wirt2L_deriv2 H, bpzWM_softMassReal_eq H]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_pow]
  ring

/-! ### Pathwise bounds on the meromorphic moments -/

/-- `|∫ k/(z − x)| ≤ ∫ w |x − z|^{2a−1}`. -/
theorem bpzWM_norm_J1_le (H : BPZWMData a w k m z) :
    ‖∫ x, k x / (z - x) ∂m‖ ≤ ∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m := by
  refine norm_integral_le_of_norm_le (bpzWM_integrable_w1 H) ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  have h := bpz_norm_div_root_pow a 1 (H.hw0 x) hx
  rw [bpzWM_normSq_eq H x] at h
  simpa using h.le

/-- `|∫ k/(z − x)²| ≤ ∫ w |x − z|^{2a−2}`. -/
theorem bpzWM_norm_J2_le (H : BPZWMData a w k m z) :
    ‖∫ x, k x / (z - x) ^ 2 ∂m‖ ≤ ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  refine norm_integral_le_of_norm_le (bpzWM_integrable_w2 H) ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  have h := bpz_norm_div_root_pow a 2 (H.hw0 x) hx
  rw [bpzWM_normSq_eq H x] at h
  exact h.le

/-- The pathwise bound `|I^{-s-2} (∫ k/(z − x))²| ≤ I^{-(s+1)} ∫ (1 + t^{-2}) k`. -/
theorem bpzWM_norm_T2_le (H : BPZWMData a w k m z) (s : ℝ) (hI : 0 < ∫ x, k x ∂m) :
    ‖((∫ x, k x ∂m) ^ (-s - 2) : ℝ) * (∫ x, k x / (z - x) ∂m) ^ 2‖ ≤
      (∫ x, k x ∂m) ^ (-(s + 1)) * ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := by
  have hJ :=
    calc ‖∫ x, k x / (z - x) ∂m‖ ^ 2
        ≤ (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (bpzWM_norm_J1_le H) 2
      _ ≤ (∫ x, k x ∂m) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := bpzWM_cauchySchwarz H
      _ ≤ _ := mul_le_mul_of_nonneg_left (bpzWM_n2_le H) hI.le
  set I : ℝ := ∫ x, k x ∂m with hIdef
  set G : ℝ := ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m with hGdef
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _)]
  conv_rhs => lhs; rhs; equals -s - 1 => ring
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hI.le _)) ?_
  rw [← show I ^ (-s - 2) * I = I ^ (-s - 1) by
    have := bpzRpow_pred_mul hI (-s - 1)
    rwa [show -s - 1 - 1 = -s - 2 by ring] at this]; ring

/-! ### The four-point setting -/

/-- Almost surely the pathwise hypotheses hold for the four-point weight, and the four-point
mass is positive. -/
theorem bpzWM_good_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, BPZWMData (γ * χ / 2) (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (M ω) z ∧
      0 < ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω := by
  filter_upwards [gmc_noAtoms_ae P X hX γ hγ hγ2 M hM hMm,
    bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM hχ hα₁ hα₂
      hα₃ (le_refl 1) hz0 hz1] with ω hat ⟨hgi, hpos, hfin⟩
  refine ⟨⟨(by positivity), ha1, measurable_bpzBaseWeight, bpzBaseWeight_nonneg, fun x => ?_, hat z, hgi⟩, ?_⟩
  · rw [bpzSoftWeight_zero_norm]
    conv_rhs => arg 1; arg 2; equals γ * χ => ring
  · have h := bpzSoftI_eq_toReal (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 (M ω) z
    rw [bpzSoftI_eq_integral] at h
    exact h ▸ ENNReal.toReal_pos hpos.ne' hfin.ne

/-! ### Integrability of the moment fields -/

/-- The first moment field of the four-point mass is integrable. -/
theorem bpzWM_integrable_momField1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := by
  refine Integrable.mono' ((bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1).const_mul (2 * (γ * χ / 2) * s))
    (bpz_stronglyMeasurable_momField1 hMm (γ * χ / 2) s 0 measurable_bpzBaseWeight
      measurable_bpzBaseWeight z).aestronglyMeasurable ?_
  filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
    with ω ⟨H, hI⟩
  /- The first moment field is bounded by `2as · I^{-(s+1)} ∫ (1 + t^{-2}) k`. -/
  unfold bpzMomField1
  rw [bpzWM_softMassReal_eq H, show -(s + 1) = -s - 1 by ring, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg (Real.rpow_nonneg hI.le _)]
  have ha := H.ha
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ((bpzWM_norm_deriv_le H).trans
    (mul_le_mul_of_nonneg_left (by
        refine integral_mono_ae (bpzWM_integrable_w1 H) H.hg ?_
        filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
        exact bpzWM_w1_le H.hw0 H.hk hx) (by positivity))) (mul_nonneg hs (Real.rpow_nonneg hI.le _))) ?_
  ring

/-- The second moment field of the four-point mass is integrable. -/
theorem bpzWM_integrable_momField2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := by
  refine Integrable.mono'
    ((bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
      hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1).const_mul (4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
      s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))))
    (bpz_stronglyMeasurable_momField2 hMm (γ * χ / 2) s 0 measurable_bpzBaseWeight
      measurable_bpzBaseWeight z).aestronglyMeasurable ?_
  filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
    with ω ⟨H, hI⟩
  exact bpzWM_norm_momField2_le H hs hI

/-! ### Integrability of the meromorphic moments -/

/-- `I^{-s-2} (∫ k/(z − x))²` is integrable. -/
theorem bpzWM_integrable_T2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) *
        (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω) ^ 2) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine Integrable.mono' (bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1) ?_ ?_
  · exact ((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
      (((bpz_stronglyMeasurable_integral_measure
        ((Complex.measurable_ofReal.comp hkm).div
          (measurable_const.sub measurable_id)).stronglyMeasurable).measurable.comp hMm).pow_const 2)).aestronglyMeasurable
  · filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
      with ω ⟨H, hI⟩
    exact bpzWM_norm_T2_le H s hI

/-- `I^{-s-1} ∫ k/(z − x)²` is integrable. -/
theorem bpzWM_integrable_T1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
        ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂M ω) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine Integrable.mono' (bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1) ?_ ?_
  · exact ((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
      ((bpz_stronglyMeasurable_integral_measure
        ((Complex.measurable_ofReal.comp hkm).div
          ((measurable_const.sub measurable_id).pow_const 2)).stronglyMeasurable).measurable.comp hMm)).aestronglyMeasurable
  · filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
      with ω ⟨H, hI⟩
    /- The pathwise bound `|I^{-s-1} ∫ k/(z − x)²| ≤ I^{-(s+1)} ∫ (1 + t^{-2}) k`. -/
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _)]
    conv_rhs => lhs; rhs; equals -s - 1 => ring
    exact mul_le_mul_of_nonneg_left ((bpzWM_norm_J2_le H).trans (bpzWM_n2_le H))
      (Real.rpow_nonneg hI.le _)

/-! ### The Wirtinger combinations of the expected moment fields -/

/-- **The Wirtinger combination of the expected first moment field.** The first moment field
`−s I^{−s−1} DI` of the four-point mass is integrable, and the Wirtinger combination of its
expectation is `−s a E₁`. -/
theorem bpz_wirtL_momField1_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
    bpzWirtL (∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) =
      -((s * (γ * χ / 2) : ℝ) : ℂ) * bpzMomE1 P M γ χ α₁ α₂ α₃ s z := by
  have hint := bpzWM_integrable_momField1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  refine ⟨hint, ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm bpzWirtL hint, integral_congr_ae (by
      filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
        with ω hω
      exact bpzWM_wirtL_momField1 hω.1 s),
    integral_const_mul]
  rfl

/-- **The Wirtinger combination of the expected second moment field.** The second moment field
`s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I` of the four-point mass is integrable, and the second
Wirtinger combination of its expectation is `s(s+1) a² D₂ − s a (a − 1) D₁`. -/
theorem bpz_wirt2L_momField2_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
    bpzWirt2L (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) =
      ((s * (s + 1) * (γ * χ / 2) ^ 2 : ℝ) : ℂ) * bpzMomD2 P M γ χ α₁ α₂ α₃ s z -
        ((s * (γ * χ / 2) * (γ * χ / 2 - 1) : ℝ) : ℂ) * bpzMomD1 P M γ χ α₁ α₂ α₃ s z := by
  have hint := bpzWM_integrable_momField2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  refine ⟨hint, ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm bpzWirt2L hint, integral_congr_ae (by
      filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
        with ω hω
      exact bpzWM_wirt2L_momField2 hω.1 s),
    integral_sub ((bpzWM_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).const_mul _) ((bpzWM_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

end DOZZ.Proofs

end

section

/-! # The complex combination of the four real Ward left sides

For the test functions `Re g` and `Im g` in the directions `1` and `i`, the combination
`(L_{Re,1} + i L_{Im,1} - i L_{Re,i} + L_{Im,i}) / 2` of the four real left sides `bpzWardLHS` is
the explicit combination `c₀ J + c₁ E₁ + c₂ D₁` of the moments `J`, `E₁`, `D₁`.

The proof is a pointwise identity (the Wirtinger derivative of `g k̃`), integrated first against
the chaos measure and then against the probability measure. The integrability needed to split the
integrals comes from the dominating weight `(1 + |x - z|^{-2}) k`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The complex combination `(a + i b - i c + d) / 2` of four real numbers. -/
def bpzWCL_comb (a b c d : ℝ) : ℂ :=
  ((a : ℂ) + Complex.I * (b : ℂ) - Complex.I * (c : ℂ) + (d : ℂ)) / 2

/-- The `x`-integrand of the real Ward identity for `ℓ ∘ g` in the direction `v`. -/
def bpzWCL_F (γ χ α₁ α₂ α₃ : ℝ) (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (v x : ℂ) : ℝ :=
  fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v *
    normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ))

/-- The dominating weight `(1 + |x - z|^{-2}) k(x)`. -/
def bpzWCL_g (γ χ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x

/-! ### Integration of the combination -/

/-- The combination commutes with integration. -/
theorem bpzWCL_integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c d : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    bpzWCL_comb (∫ t, a t ∂μ) (∫ t, b t ∂μ) (∫ t, c t ∂μ) (∫ t, d t ∂μ) =
      ∫ t, bpzWCL_comb (a t) (b t) (c t) (d t) ∂μ := by
  unfold bpzWCL_comb
  have h1 : Integrable (fun t => (a t : ℂ)) μ := ha.ofReal
  have h2 : Integrable (fun t => Complex.I * b t) μ := hb.ofReal.const_mul _
  have h3 : Integrable (fun t => Complex.I * c t) μ := hc.ofReal.const_mul _
  have h4 : Integrable (fun t => (d t : ℂ)) μ := hd.ofReal
  have h12 : Integrable (fun t => a t + Complex.I * b t) μ := h1.add h2
  have h123 : Integrable (fun t => a t + Complex.I * b t - Complex.I * c t) μ :=
    h12.sub h3
  rw [integral_div, integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal]

/-- The combination is homogeneous. -/
theorem bpzWCL_comb_mul (r a b c d : ℝ) :
    bpzWCL_comb (r * a) (r * b) (r * c) (r * d) = r * bpzWCL_comb a b c d := by
  unfold bpzWCL_comb
  push_cast
  ring

/-! ### Elementary bounds -/

/-- The weight `k` is dominated by the dominating weight. -/
theorem bpzWCL_le_g (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ≤ bpzWCL_g γ χ α₁ α₂ α₃ z x := by
  have h := bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))
  exact le_mul_of_one_le_left (bpzSoftWeight_nonneg 0 z x) (by linarith)

/-- `|k / (z - x)| ≤ (1 + |x - z|^{-2}) k`. -/
theorem bpzWCL_norm_div_le {k : ℝ} (hk : 0 ≤ k) (x z : ℂ) :
    ‖k / (z - x)‖ ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k := by
  have h0 := bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))
  rcases eq_or_ne x z with rfl | hxz
  · refine le_trans (le_of_eq ?_) (mul_nonneg (by linarith) hk)
    simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk, norm_sub_rev,
      bpz_rpow_neg_two (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)).le]
    refine le_of_eq_of_le (b := ‖x - z‖⁻¹ * k) ?_ ?_
    · ring
    exact mul_le_mul_of_nonneg_right (by
      rw [← inv_pow]
      linarith [sq_nonneg (‖x - z‖⁻¹ - 1 / 2)]) hk

/-- `|k / (z - x)²| ≤ (1 + |x - z|^{-2}) k`. -/
theorem bpzWCL_norm_div_sq_le {k : ℝ} (hk : 0 ≤ k) (x z : ℂ) :
    ‖k / (z - x) ^ 2‖ ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k := by
  have h0 := bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))
  rcases eq_or_ne x z with rfl | hxz
  · refine le_trans (le_of_eq ?_) (mul_nonneg (by linarith) hk)
    simp
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk, norm_sub_rev,
      bpz_rpow_neg_two (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)).le]
    grind

/-! ### The pointwise identity -/

/-- Pointwise, the combination of the four integrands is the weight `k` times a partial-fraction
expression in `1 / (z - x)`. -/
theorem bpzWCL_pointwise {z x : ℂ} (hx : x ∈ bpzRegular z) :
    bpzWCL_comb (bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM 1 x)
        (bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM 1 x)
        (bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM Complex.I x)
        (bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM Complex.I x) =
      (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℂ) *
        (((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) +
          (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
            ((γ * α₂ / 2 : ℝ) : ℂ) * z) / (z - x) +
          ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) / (z - x) ^ 2) := by
  /- The coefficient identity. -/
  have hW := bpz_wirtinger_g_tildeWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx
  conv at hW => rhs; rhs; equals ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) +
    (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
      ((γ * α₂ / 2 : ℝ) : ℂ) * z) / (z - x) +
    (1 - γ * χ / 2 : ℝ) * (z * (z - 1)) / (z - x) ^ 2 =>
    obtain ⟨h0, h1, hz⟩ := hx
    unfold bpzGfun
    rw [bpz_g_coefficients_alg x z ((γ * χ / 2 : ℝ) : ℂ) ((γ * α₁ / 2 : ℝ) : ℂ)
      ((γ * α₂ / 2 : ℝ) : ℂ) h0 (sub_ne_zero.mpr h1) (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hz.symm)]
    push_cast
    ring
  unfold bpzWCL_comb bpzWCL_F
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, show bpzG = bpzGfun from rfl,
    bpzSoftWeight_zero_eq]
  generalize normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) = r
  push_cast at hW ⊢
  linear_combination (r : ℂ) * hW

/-! ### Integrability of the `x`-integrands -/

/-- On the regular region the integrand is dominated by a multiple of the weight `g`. -/
theorem bpzWCL_F_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ bpzRegular z,
      |bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x| ≤ A * bpzWCL_g γ χ α₁ α₂ α₃ z x := by
  obtain ⟨A, hA0, hA⟩ := bpz_g_fderiv_bound (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx => ?_⟩
  have hn : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) :=
    Real.rpow_nonneg (bpz_normPlus_pos x).le _
  unfold bpzWCL_F bpzWCL_g
  rw [abs_mul, abs_of_nonneg hn, bpzSoftWeight_zero_eq]
  refine (mul_le_mul_of_nonneg_right (hA x hx) hn).trans (le_of_eq ?_)
  ring

/-- The integrand is measurable. -/
theorem bpzWCL_F_measurable (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    Measurable (bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v) :=
  (measurable_fderiv_apply_const ℝ _ v).mul (bpz_measurable_normPlus.pow_const _)

/-- A bound for the integral of the integrand, uniform in the measure. -/
theorem bpzWCL_norm_integral_F_le {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : Measure ℂ, Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m →
      (∀ᵐ x ∂m, x ∈ bpzRegular z) →
        ‖∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x ∂m‖ ≤ A * ∫ x, bpzWCL_g γ χ α₁ α₂ α₃ z x ∂m := by
  obtain ⟨A, hA0, hA⟩ := bpzWCL_F_bound (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    hz0 hz1 ℓ v
  refine ⟨A, hA0, fun m hg hreg => ?_⟩
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul A) ?_
  filter_upwards [hreg] with x hx
  exact hA x hx

/-- Integrability of `k` from integrability of `g`. -/
theorem bpzWCL_integrable_k {z : ℂ} {m : Measure ℂ}
    (hg : Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m) :
    Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) m :=
  hg.mono' (measurable_bpzSoftWeight 0 z).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (bpzSoftWeight_nonneg 0 z x)]
    exact bpzWCL_le_g z x)

/-- Integrability of `k(x) / (z - x)` from integrability of `g`. -/
theorem bpzWCL_integrable_div {z : ℂ} {m : Measure ℂ}
    (hg : Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m) :
    Integrable (fun x => bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (z - x)) m :=
  hg.mono' ((Complex.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)).div
    (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun x => bpzWCL_norm_div_le (bpzSoftWeight_nonneg 0 z x) x z)

/-- Integrability of `k(x) / (z - x)²` from integrability of `g`. -/
theorem bpzWCL_integrable_div_sq {z : ℂ} {m : Measure ℂ}
    (hg : Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m) :
    Integrable (fun x => bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (z - x) ^ 2) m :=
  hg.mono' ((Complex.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)).div
    ((measurable_const.sub measurable_id).pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => bpzWCL_norm_div_sq_le (bpzSoftWeight_nonneg 0 z x) x z)

/-! ### The inner integral -/

/-- Integration of a combination `c₀ f + c₁ g + c₂ h` of integrable complex functions. -/
theorem bpzWCL_integral_three {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℂ}
    (c₀ c₁ c₂ : ℂ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ t, (c₀ * f t + c₁ * g t + c₂ * h t) ∂μ =
      c₀ * ∫ t, f t ∂μ + c₁ * ∫ t, g t ∂μ + c₂ * ∫ t, h t ∂μ := by
  have h0 := hf.const_mul c₀
  have h1 := hg.const_mul c₁
  have h2 := hh.const_mul c₂
  have h01 : Integrable (fun t => c₀ * f t + c₁ * g t) μ := h0.add h1
  rw [integral_add h01 h2, integral_add h0 h1, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- For a measure charging only the regular region and integrating `g`, the combination of the four
real integrals is `c₀ I + c₁ ∫ k/(z - x) + c₂ ∫ k/(z - x)²`. -/
theorem bpzWCL_inner {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {m : Measure ℂ}
    (hg : Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m) (hreg : ∀ᵐ x ∂m, x ∈ bpzRegular z) :
    bpzWCL_comb (∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM 1 x ∂m)
        (∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM 1 x ∂m)
        (∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM Complex.I x ∂m)
        (∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM Complex.I x ∂m) =
      ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) *
          ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m +
        (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
          ((γ * α₂ / 2 : ℝ) : ℂ) * z) *
          ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂m +
        (1 - γ * χ / 2 : ℝ) * (z * (z - 1)) *
          ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (z - x) ^ 2 ∂m := by
  /- The integrand is integrable against any measure for which `g` is integrable and which charges
only the regular region. -/
  have bpzWCL_F_integrable (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : Integrable (bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v) m := by
    obtain ⟨A, -, hA⟩ := bpzWCL_F_bound (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
      hz0 hz1 ℓ v
    refine (hg.const_mul A).mono' (bpzWCL_F_measurable z ℓ v).aestronglyMeasurable ?_
    filter_upwards [hreg] with x hx
    exact hA x hx
  have hF := bpzWCL_F_integrable
  rw [bpzWCL_integral_comb (hF Complex.reCLM 1) (hF Complex.imCLM 1)
    (hF Complex.reCLM Complex.I) (hF Complex.imCLM Complex.I)]
  have hk : Integrable (fun x => (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℂ)) m :=
    (bpzWCL_integrable_k hg).ofReal
  rw [← integral_complex_ofReal, ← bpzWCL_integral_three _ _ _ hk (bpzWCL_integrable_div hg)
    (bpzWCL_integrable_div_sq hg)]
  refine integral_congr_ae ?_
  filter_upwards [hreg] with x hx
  rw [bpzWCL_pointwise hx]
  ring

/-! ### The good samples and the dominating function -/

/-- The properties of a sample `m` of the chaos used in the pathwise computation: the weight `g`
is integrable, the four-point mass is positive, and `m` charges only the regular region. -/
def bpzWCL_Good (γ χ α₁ α₂ α₃ : ℝ) (z : ℂ) (m : Measure ℂ) : Prop :=
  Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m ∧
    0 < ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m ∧ ∀ᵐ x ∂m, x ∈ bpzRegular z

/-- The dominating function `I^e ∫ g dm` of the outer integrands. -/
def bpzWCL_dom (γ χ α₁ α₂ α₃ : ℝ) (z : ℂ) (e : ℝ) (m : Measure ℂ) : ℝ :=
  (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ e * ∫ x, bpzWCL_g γ χ α₁ α₂ α₃ z x ∂m

/-- Almost every sample is good, and the dominating function is integrable. -/
theorem bpzWCL_good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {q : ℝ} (hq1 : 1 ≤ q) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    (∀ᵐ ω ∂P, bpzWCL_Good γ χ α₁ α₂ α₃ z (M ω)) ∧
      Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z (-q) (M ω)) P := by
  refine ⟨?_, bpz_singular_dom_integrable P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1⟩
  filter_upwards [bpz_singular_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hq1 hz0 hz1,
    bpz_ae_regular P X hX hγ hγ2 M hM z] with ω hω hreg
  obtain ⟨hg, hpos, hfin⟩ := hω
  refine ⟨hg, ?_, hreg⟩
  have h := bpzSoftI_eq_toReal (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 (M ω) z
  rw [bpzSoftI_eq_integral] at h
  exact h ▸ ENNReal.toReal_pos hpos.ne' hfin.ne

/-! ### Integrability of the `ω`-integrands -/

/-- The four-point mass is a measurable function of the sample. -/
theorem bpzWCL_measurable_I {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) (z : ℂ) :
    Measurable fun ω => ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω :=
  (measurable_integral_measure (measurable_bpzSoftWeight 0 z)).comp hMm

/-- The outer integrands built from the real `x`-integrals are integrable. -/
theorem bpzWCL_outer_F {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ}
    (hMm : Measurable M) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {e : ℝ}
    (hgood : ∀ᵐ ω ∂P, bpzWCL_Good γ χ α₁ α₂ α₃ z (M ω))
    (hdom : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z e (M ω)) P)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    Integrable (fun ω => (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ e *
      ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x ∂M ω) P := by
  obtain ⟨A, -, hA⟩ := bpzWCL_norm_integral_F_le (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) hz0 hz1 ℓ v
  refine (hdom.const_mul A).mono'
    (((bpzWCL_measurable_I hMm z).pow_const e).mul ((measurable_integral_measure (bpzWCL_F_measurable z ℓ v)).comp hMm)).aestronglyMeasurable ?_
  filter_upwards [hgood] with ω hω
  obtain ⟨hg, hpos, hreg⟩ := hω
  have h0 := Real.rpow_nonneg hpos.le e
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, ← Real.norm_eq_abs]
  unfold bpzWCL_dom
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hA _ hg hreg) h0) ?_
  ring

/-- The outer integrands built from a complex `x`-integral dominated by `g` are integrable. -/
theorem bpzWCL_outer_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {z : ℂ} {e : ℝ} {f : ℂ → ℂ} (hf : Measurable f)
    (hfg : ∀ x, ‖f x‖ ≤ bpzWCL_g γ χ α₁ α₂ α₃ z x)
    (hgood : ∀ᵐ ω ∂P, bpzWCL_Good γ χ α₁ α₂ α₃ z (M ω))
    (hdom : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z e (M ω)) P) :
    Integrable (fun ω => ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ e : ℝ) *
      ∫ x, f x ∂M ω) P := by
  refine hdom.mono' ((Complex.measurable_ofReal.comp
    ((bpzWCL_measurable_I hMm z).pow_const e)).aestronglyMeasurable.mul ((bpz_stronglyMeasurable_integral_measure hf.stronglyMeasurable).comp_measurable hMm).aestronglyMeasurable) ?_
  filter_upwards [hgood] with ω hω
  obtain ⟨hg, hpos, -⟩ := hω
  have h0 := Real.rpow_nonneg hpos.le e
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg (Eventually.of_forall hfg)) h0

/-! ### The pathwise identity and the main theorem -/

/-- The pathwise identity: for a good sample, the combination of the four `ω`-integrands is
`c₀ I^{-s} + c₁ I^{-s-1} ∫ k/(z - x) + c₂ I^{-s-1} ∫ k/(z - x)²`. -/
theorem bpzWCL_pathwise {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (s : ℝ) {m : Measure ℂ}
    (hm : bpzWCL_Good γ χ α₁ α₂ α₃ z m) :
    bpzWCL_comb ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM 1 x ∂m)
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM 1 x ∂m)
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM Complex.I x ∂m)
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM Complex.I x ∂m) =
      ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) *
          (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s) : ℝ) : ℂ) +
        (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
          ((γ * α₂ / 2 : ℝ) : ℂ) * z) *
          (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s - 1) : ℝ) *
            ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (z - x) ∂m) +
        (1 - γ * χ / 2 : ℝ) * (z * (z - 1)) *
          (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s - 1) : ℝ) *
            ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x / (z - x) ^ 2 ∂m) := by
  obtain ⟨hg, hpos, hreg⟩ := hm
  rw [bpzWCL_comb_mul, bpzWCL_inner hz0 hz1 hg hreg, show -(s + 1) = -s - 1 by ring]
  have hIc : (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
      ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m : ℝ) : ℂ) =
        (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s) : ℝ) : ℂ) := by
    exact_mod_cast bpzRpow_pred_mul hpos _
  linear_combination (((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ)) * hIc

/-- **The combination of the four real Ward left sides.** For the test functions `Re g`, `Im g`
in the directions `1`, `i`, the combination `(L_{Re,1} + i L_{Im,1} - i L_{Re,i} + L_{Im,i}) / 2`
of the left sides `bpzWardLHS` is the explicit combination of the moments `J`, `E₁`, `D₁`. -/
theorem bpz_wardLHS_combination {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ((bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM 1 : ℂ) +
        Complex.I * (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM 1 : ℂ) -
        Complex.I * (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM Complex.I : ℂ) +
        (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM Complex.I : ℂ)) / 2 =
      ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) * (bpzMomJ P M γ χ α₁ α₂ α₃ s z : ℂ) +
        (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
          ((γ * α₂ / 2 : ℝ) : ℂ) * z) * bpzMomE1 P M γ χ α₁ α₂ α₃ s z +
        ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) * bpzMomD1 P M γ χ α₁ α₂ α₃ s z := by
  /- The power `I^r` of the four-point mass is integrable if `I^{r-1} ∫ g` is. -/
  have bpzWCL_outer_pow {r : ℝ} (hgood : ∀ᵐ ω ∂P, bpzWCL_Good γ χ α₁ α₂ α₃ z (M ω))
      (hdom : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z (r - 1) (M ω)) P) :
      Integrable (fun ω => (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ r) P := by
    refine hdom.mono' ((bpzWCL_measurable_I hMm z).pow_const r).aestronglyMeasurable ?_
    filter_upwards [hgood] with ω hω
    obtain ⟨hg, hpos, -⟩ := hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le r)]
    exact le_of_eq_of_le (bpzRpow_pred_mul hpos r).symm (mul_le_mul_of_nonneg_left (integral_mono (bpzWCL_integrable_k hg) hg (bpzWCL_le_g z))
      (Real.rpow_nonneg hpos.le _))
  have hq1 : 1 ≤ s + 1 := by linarith
  obtain ⟨hgood, hdom⟩ := bpzWCL_good P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  have hdom' : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z (-s - 1) (M ω)) P := by
    rwa [show -s - 1 = -(s + 1) by ring]
  have hF := fun (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) => bpzWCL_outer_F hMm hz0 hz1 hgood hdom ℓ v
  have hJ : Integrable (fun ω => (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s) : ℝ) : ℂ))
      P := (bpzWCL_outer_pow hgood (r := -s) hdom').ofReal
  have hkm : Measurable fun x => (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)
  have hLHS : ∀ (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ), bpzWardLHS P M γ χ α₁ α₂ α₃ s z ℓ v =
      ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(s + 1)) *
        ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x ∂M ω ∂P := fun _ _ => rfl
  show bpzWCL_comb (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM 1)
    (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM 1)
    (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM Complex.I)
    (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM Complex.I) = _
  rw [hLHS, hLHS, hLHS, hLHS, bpzWCL_integral_comb (hF _ _) (hF _ _) (hF _ _) (hF _ _),
    integral_congr_ae (hgood.mono fun ω hω => bpzWCL_pathwise hz0 hz1 s hω), bpzWCL_integral_three _ _ _ hJ (bpzWCL_outer_complex hMm (f := fun x => ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) /
      (z - x)) (hkm.div (measurable_const.sub measurable_id))
      (fun x => bpzWCL_norm_div_le (bpzSoftWeight_nonneg 0 z x) x z) hgood hdom') (bpzWCL_outer_complex hMm (f := fun x => ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) /
      (z - x) ^ 2) (hkm.div ((measurable_const.sub measurable_id).pow_const 2))
      (fun x => bpzWCL_norm_div_sq_le (bpzSoftWeight_nonneg 0 z x) x z) hgood hdom'),
    integral_complex_ofReal]
  rfl

end DOZZ.Proofs

end
