/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.BPZ.WirtingerMass
public import DOZZ.FourPoint.BPZ.MomentLimitB

/-! # Wirtinger combinations of the moment fields -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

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

variable {a : ℝ} {w k : ℂ → ℝ} {m : Measure ℂ} {z : ℂ}

private lemma bpzWM_k_nonneg' (H : BPZWMData a w k m z) (x : ℂ) : 0 ≤ k x :=
  H.hk x ▸ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (H.hw0 x)

private lemma bpzWM_w1_le' (H : BPZWMData a w k m z) {x : ℂ} (hx : x ≠ z) :
    w x * ‖x - z‖ ^ (2 * a - 1) ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x := by
  have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [H.hk x, Real.rpow_sub_one ht.ne', div_eq_mul_inv, Real.rpow_neg ht.le, Real.rpow_two, inv_pow]
  have hu : 0 ≤ ‖x - z‖ ^ (2 * a) * w x := mul_nonneg (Real.rpow_nonneg ht.le _) (H.hw0 x)
  nlinarith [mul_nonneg hu (sq_nonneg (‖x - z‖⁻¹ - 1 / 2))]

private lemma bpzWM_w2_le' (H : BPZWMData a w k m z) {x : ℂ} (hx : x ≠ z) :
    w x * ‖x - z‖ ^ (2 * a - 2) ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x := by
  have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have heq : w x * ‖x - z‖ ^ (2 * a - 2) = ‖x - z‖ ^ (-2 : ℝ) * k x := by
    rw [H.hk x, show 2 * a - 2 = 2 * a + (-2 : ℝ) by ring, Real.rpow_add ht]; ring
  rw [heq]; linarith [bpzWM_k_nonneg' H x]

/-- `w |x − z|^{2a−1}` is integrable. -/
theorem bpzWM_integrable_w1 (H : BPZWMData a w k m z) :
    Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) m := by
  refine H.hg.mono' (H.hw.mul
    ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (H.hw0 x) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact bpzWM_w1_le' H hx

/-- `w |x − z|^{2a−2}` is integrable. -/
theorem bpzWM_integrable_w2 (H : BPZWMData a w k m z) :
    Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m := by
  refine H.hg.mono' (H.hw.mul
    ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (H.hw0 x) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact bpzWM_w2_le' H hx

/-- The root weight `k = |x − z|^{2a} w` is measurable. -/
theorem bpzWM_measurable_k (H : BPZWMData a w k m z) : Measurable k := by
  rw [show k = fun x => ‖x - z‖ ^ (2 * a) * w x from funext H.hk]
  exact ((measurable_id.sub measurable_const).norm.pow_const _).mul H.hw

/-- `∫ w |x − z|^{2a−2} ≤ ∫ (1 + |x − z|^{-2}) k`. -/
theorem bpzWM_n2_le (H : BPZWMData a w k m z) :
    ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m ≤ ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m :=
  integral_mono_ae (bpzWM_integrable_w2 H) H.hg <|
    (bpz_ae_ne_of_measure_singleton H.hz).mono fun _ hx => bpzWM_w2_le' H hx

/-- The softened mass at `ε = 0` is `∫ k`. -/
theorem bpzWM_softMassReal_eq (H : BPZWMData a w k m z) :
    bpzSoftMassReal a 0 w m z = ∫ x, k x ∂m :=
  integral_congr_ae <| Eventually.of_forall fun x => by
    show (Complex.normSq (x - z) + (0 : ℝ) ^ 2) ^ a * w x = k x
    rw [show ((0 : ℝ) ^ 2) = 0 by norm_num, add_zero, bpz_normSq_rpow_eq, H.hk x]

/-- `|x − z|^{2a} w = k`, in the form produced by the Wirtinger computations. -/
theorem bpzWM_normSq_eq (H : BPZWMData a w k m z) (x : ℂ) :
    Complex.normSq (x - z) ^ a * w x = k x := by
  rw [H.hk x, bpz_normSq_rpow_eq]

private lemma bpzWM_cs (H : BPZWMData a w k m z) :
    (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2 ≤
      (∫ x, k x ∂m) * ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := by
  have hkI : Integrable k m :=
    H.hg.mono' (bpzWM_measurable_k H).aestronglyMeasurable <| Eventually.of_forall fun x => by
      have hk0 := bpzWM_k_nonneg' H x; rw [Real.norm_of_nonneg hk0]
      nlinarith [Real.rpow_nonneg (norm_nonneg (x - z)) (-2 : ℝ)]
  have hw0 : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a)) m :=
    hkI.congr (Eventually.of_forall fun x => by rw [H.hk x, mul_comm])
  have hcs := bpz_near_cauchySchwarz H.hw H.hw0 H.hz hw0 (bpzWM_integrable_w2 H)
  rw [integral_congr_ae (Eventually.of_forall fun x => by rw [H.hk x, mul_comm])] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (bpzWM_n2_le H) (integral_nonneg (bpzWM_k_nonneg' H)))

private lemma bpzWM_pow_step {I : ℝ} (hI : 0 < I) (s : ℝ) :
    I ^ (-s - 2) * I = I ^ (-s - 1) := by
  simpa [show -s - 1 - 1 = -s - 2 by ring] using bpzRpow_pred_mul hI (-s - 1)

private lemma bpzWM_measJ {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) {k : ℂ → ℝ} (hk : Measurable k) (z : ℂ) (n : ℕ) :
    Measurable (fun ω => ∫ x, ((k x : ℝ) : ℂ) / (z - x) ^ n ∂M ω) :=
  (bpz_stronglyMeasurable_integral_measure (f := fun x : ℂ => ((k x : ℝ) : ℂ) / (z - x) ^ n)
    ((Complex.measurable_ofReal.comp hk).div
      ((measurable_const.sub measurable_id).pow_const n)).stronglyMeasurable).measurable.comp hMm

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
  refine ⟨⟨by positivity, ha1, measurable_bpzBaseWeight, bpzBaseWeight_nonneg, fun x => ?_, hat z, hgi⟩, ?_⟩
  · rw [bpzSoftWeight_zero_norm, show 2 * (γ * χ / 2) = γ * χ by ring]
  · have h := bpzSoftI_eq_toReal (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 (M ω) z
    rw [bpzSoftI_eq_integral] at h
    exact h ▸ ENNReal.toReal_pos hpos.ne' hfin.ne

/-- `I^{-s-2} (∫ k/(z − x))²` is integrable. -/
theorem bpzWM_integrable_T2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) *
        (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω) ^ 2) P := by
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine hdom.mono' ((Complex.measurable_ofReal.comp
      (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
      ((by simpa using bpzWM_measJ hMm hkm z 1).pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1] with ω ⟨H, hI⟩
  have hJ1 : ‖∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω‖ ≤
      ∫ x, bpzBaseWeight γ χ α₁ α₂ α₃ x * ‖x - z‖ ^ (2 * (γ * χ / 2) - 1) ∂M ω :=
    norm_integral_le_of_norm_le (bpzWM_integrable_w1 H) <|
      (bpz_ae_ne_of_measure_singleton H.hz).mono fun x hx => by
        have h := bpz_norm_div_root_pow (γ * χ / 2) 1 (H.hw0 x) hx
        rw [bpzWM_normSq_eq H x] at h; simpa using h.le
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _),
    show -(s + 1) = -s - 1 by ring]
  calc _ ≤ (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) *
          ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) *
            ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) hJ1 2).trans (bpzWM_cs H))
          (Real.rpow_nonneg hI.le _)
    _ = _ := by rw [← mul_assoc, bpzWM_pow_step hI s]

/-- `I^{-s-1} ∫ k/(z − x)²` is integrable. -/
theorem bpzWM_integrable_T1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
        ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂M ω) P := by
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine hdom.mono' ((Complex.measurable_ofReal.comp
      (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
      (bpzWM_measJ hMm hkm z 2)).aestronglyMeasurable ?_
  filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1] with ω ⟨H, hI⟩
  have hJ2 : ‖∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂M ω‖ ≤
      ∫ x, bpzBaseWeight γ χ α₁ α₂ α₃ x * ‖x - z‖ ^ (2 * (γ * χ / 2) - 2) ∂M ω :=
    norm_integral_le_of_norm_le (bpzWM_integrable_w2 H) <|
      (bpz_ae_ne_of_measure_singleton H.hz).mono fun x hx => by
        have h := bpz_norm_div_root_pow (γ * χ / 2) 2 (H.hw0 x) hx
        rw [bpzWM_normSq_eq H x] at h; simpa using h.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _),
    show -(s + 1) = -s - 1 by ring]
  exact mul_le_mul_of_nonneg_left (hJ2.trans (bpzWM_n2_le H)) (Real.rpow_nonneg hI.le _)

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
  set a := γ * χ / 2
  have hgood := bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1
  have hint : Integrable (fun ω => bpzMomField1 a s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := by
    refine (hdom.const_mul (2 * a * s)).mono'
      (bpz_stronglyMeasurable_momField1 hMm a s 0 measurable_bpzBaseWeight
        measurable_bpzBaseWeight z).aestronglyMeasurable ?_
    filter_upwards [hgood] with ω ⟨H, hI⟩
    unfold bpzMomField1
    rw [bpzWM_softMassReal_eq H, show -(s + 1) = -s - 1 by ring, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg (Real.rpow_nonneg hI.le _)]
    have hn1 := integral_mono_ae (bpzWM_integrable_w1 H) H.hg <|
      (bpz_ae_ne_of_measure_singleton H.hz).mono fun _ hx => bpzWM_w1_le' H hx
    have hD := (norm_bpzSoftMassDeriv_le_near H.ha H.ha1 H.hw0 H.hz (bpzWM_integrable_w1 H)).trans
      (mul_le_mul_of_nonneg_left hn1 (by linarith [H.ha]))
    have := mul_le_mul_of_nonneg_left hD (mul_nonneg hs (Real.rpow_nonneg hI.le _))
    linarith
  refine ⟨hint, ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm bpzWirtL hint]
  have hae : ∀ᵐ ω ∂P, bpzWirtL (bpzMomField1 a s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) =
      -((s * a : ℝ) : ℂ) *
        ((((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω) := by
    filter_upwards [hgood] with ω ⟨H, _⟩
    unfold bpzMomField1
    rw [map_smul, Complex.real_smul, bpzWM_softMassReal_eq H,
      bpzWirtL_softMassDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)]
    simp only [bpzWM_normSq_eq H, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  rw [integral_congr_ae hae, integral_const_mul]; rfl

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
  set a := γ * χ / 2
  have hgood := bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1
  have hint : Integrable (fun ω => bpzMomField2 a s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := by
    refine (hdom.const_mul (4 * a ^ 2 * s * (s + 1) + s * (4 * a * (1 - a) + 2 * a))).mono'
      (bpz_stronglyMeasurable_momField2 hMm a s 0 measurable_bpzBaseWeight
        measurable_bpzBaseWeight z).aestronglyMeasurable ?_
    filter_upwards [hgood] with ω ⟨H, hI⟩
    unfold bpzMomField2; rw [bpzWM_softMassReal_eq H, show -(s + 1) = -s - 1 by ring]
    set I := ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω
    set G := ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω
    have hD1 := norm_bpzSoftMassDeriv_le_near H.ha H.ha1 H.hw0 H.hz (bpzWM_integrable_w1 H)
    have hDD : ‖bpzSoftMassDeriv a 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z‖ *
        ‖bpzSoftMassDeriv a 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z‖ ≤ 4 * a ^ 2 * (I * G) := by
      rw [← sq]
      calc _ ≤ (2 * a * ∫ x, bpzBaseWeight γ χ α₁ α₂ α₃ x * ‖x - z‖ ^ (2 * a - 1) ∂M ω) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hD1 2
        _ = 4 * a ^ 2 * (∫ x, bpzBaseWeight γ χ α₁ α₂ α₃ x * ‖x - z‖ ^ (2 * a - 1) ∂M ω) ^ 2 := by ring
        _ ≤ 4 * a ^ 2 * (I * G) := mul_le_mul_of_nonneg_left (bpzWM_cs H) (by positivity)
    have hD2 : ‖bpzSoftMassDeriv2 a 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z‖ ≤
        (4 * a * (1 - a) + 2 * a) * G :=
      (norm_bpzSoftMassDeriv2_le_near (ε := 0) H.ha H.ha1 H.hw0 H.hz (bpzWM_integrable_w2 H)).trans
        (mul_le_mul_of_nonneg_left (bpzWM_n2_le H) (by have := H.ha; have := H.ha1; nlinarith))
    have h1 : 0 ≤ I ^ (-s - 1) := Real.rpow_nonneg hI.le _
    have hc : 0 ≤ s * (s + 1) * I ^ (-s - 2) :=
      mul_nonneg (mul_nonneg hs (by linarith)) (Real.rpow_nonneg hI.le _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg hs, abs_of_nonneg h1, ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ s * (s + 1) * I ^ (-s - 2) * (4 * a ^ 2 * (I * G)) +
            s * I ^ (-s - 1) * ((4 * a * (1 - a) + 2 * a) * G) :=
          add_le_add (mul_le_mul_of_nonneg_left hDD hc)
            (mul_le_mul_of_nonneg_left hD2 (mul_nonneg hs h1))
      _ = _ := by rw [← bpzWM_pow_step hI s]; ring
  have hT2 := bpzWM_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  have hT1 := bpzWM_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  refine ⟨hint, ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm bpzWirt2L hint]
  have hae : ∀ᵐ ω ∂P, bpzWirt2L (bpzMomField2 a s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) =
      ((s * (s + 1) * a ^ 2 : ℝ) : ℂ) *
        ((((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) *
          (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω) ^ 2) -
      ((s * a * (a - 1) : ℝ) : ℂ) *
        ((((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂M ω) := by
    filter_upwards [hgood] with ω ⟨H, _⟩
    unfold bpzMomField2
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, bpzWirt2L_smulRight,
      bpzWM_softMassReal_eq H,
      bpzWirtL_softMassDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H),
      bpzWirt2L_softMassDeriv2_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)]
    simp only [bpzWM_normSq_eq H, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow]; ring
  rw [integral_congr_ae hae, integral_sub (hT2.const_mul _) (hT1.const_mul _),
    integral_const_mul, integral_const_mul]; rfl

end DOZZ.Proofs
