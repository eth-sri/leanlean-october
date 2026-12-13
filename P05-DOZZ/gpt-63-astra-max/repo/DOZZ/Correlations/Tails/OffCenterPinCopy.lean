/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.WeightedLocalRange

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! Gaussian regression of the correlated off-center pin in the one-insertion tail argument.
The radial Brownian motion is independent of the entire pin/lateral block;
subtracting the regression on the pin separates that block into independent parts. -/

/-! Replace the correlated pin by an independent copy after Gaussian regression.
The full coordinate law is preserved, including the pin coordinate. -/

/-- The regressed Gaussian family can be restored with an independent copy of the pin.
The equality concerns the whole product sigma algebra, not only scalar marginals. -/
theorem gaussian_pin_copy_law
    {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Option I → Ω → ℝ) (hZ : IsGaussianProcess Z P)
    (hZm : Measurable (fun ω j => Z j ω))
    (v : ℝ) (hv : v ≠ 0) (hvar : covariance (Z none) (Z none) P = v) :
    P.map (fun ω j => Z j ω) =
      (P.prod P).map (fun q j => j.elim (Z none q.2) (fun i =>
        Z (some i) q.1 + (covariance (Z (some i)) (Z none) P / v) *
          (Z none q.2 - Z none q.1))) := by
  /- The regression residual is independent of the pin. No independence of the original
lateral field and the pin is asserted. -/
  have gaussian_regression_indep :
      IndepFun (Z none)
        (fun ω => fun i => Z (some i) ω -
          covariance (Z (some i)) (Z none) P / v * Z none ω) P := by
    let : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    let a := fun i => covariance (Z (some i)) (Z none) P / v
    /- Regression on a nondegenerate coordinate preserves joint Gaussianity. -/
    have hG :
        IsGaussianProcess (fun j : Option I => fun ω =>
          j.elim (Z none ω) (fun i => Z (some i) ω - a i * Z none ω)) P := by
      classical
      apply hZ.of_isGaussianProcess
      intro j
      let S : Finset (Option I) := {j, none}
      let p : S := ⟨j, by simp [S]⟩
      let q : S := ⟨none, by simp [S]⟩
      let L : (S → ℝ) →L[ℝ] ℝ :=
        match j with
        | none => ContinuousLinearMap.proj q
        | some i => ContinuousLinearMap.proj p - a i • ContinuousLinearMap.proj q
      refine ⟨S, L, fun ω => ?_⟩
      cases j <;> simp [L, p, q, Finset.restrict_def]
    have hJoint : IsGaussianProcess
        (Sum.elim (fun _ : Unit => Z none)
          (fun i ω => Z (some i) ω - a i * Z none ω)) P := by
      convert hG.comp_right (Sum.elim (fun _ => none) some) using 1
      funext j ω
      cases j <;> rfl
    have h := hJoint.indepFun_of_covariance_eq_zero
      (fun _ => hZ.aemeasurable none) (fun i => hG.aemeasurable (some i))
      (fun _ i => ?_)
    · exact h.comp (measurable_pi_apply ()) measurable_id
    · have hN := (hZ.hasGaussianLaw_eval none).memLp_two
      rw [covariance_comm, covariance_fun_sub_left (hZ.hasGaussianLaw_eval (some i)).memLp_two (hN.const_mul _) hN,
        covariance_const_mul_left, hvar]
      grind
  let : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let a : I → ℝ := fun i => covariance (Z (some i)) (Z none) P / v
  let R : Ω → I → ℝ := fun ω i => Z (some i) ω - a i * Z none ω
  have hN : Measurable (Z none) := (measurable_pi_apply none).comp hZm
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((measurable_pi_apply (some i)).comp hZm).sub (hN.const_mul _)
  have hNR := (gaussian_regression_indep).map_prod_eq_prod_map_map hN.aemeasurable hR.aemeasurable
  have hRc : Measurable (fun q : Ω × Ω => R q.1) := hR.comp measurable_fst
  have hNc : Measurable (fun q : Ω × Ω => Z none q.2) := hN.comp measurable_snd
  have hcopy := (indepFun_prod (μ := P) (ν := P) hR hN).symm.map_prod_eq_prod_map_map
    hNc.aemeasurable hRc.aemeasurable
  conv at hcopy => rhs; lhs; rw [← Function.comp_def, ← Measure.map_map hN measurable_snd,
    measurePreserving_snd.map_eq]
  conv at hcopy => rhs; rhs; rw [← Function.comp_def, ← Measure.map_map hR measurable_fst,
    measurePreserving_fst.map_eq]
  rw [← hNR] at hcopy
  let restore : ℝ × (I → ℝ) → Option I → ℝ := fun q j =>
    j.elim q.1 (fun i => q.2 i + a i * q.1)
  have hr : Measurable restore := by
    apply measurable_pi_iff.mpr
    intro j
    cases j with
    | none => exact measurable_fst
    | some i =>
      exact ((measurable_pi_apply i).comp measurable_snd).add
        (measurable_fst.const_mul (a i))
  have he := congrArg (fun μ => μ.map restore) hcopy
  rw [Measure.map_map hr (hNc.prodMk hRc),
    Measure.map_map hr (hN.prodMk hR)] at he
  have hsource : (restore ∘ fun ω => (Z none ω, R ω)) = fun ω j => Z j ω := by
    funext ω j
    cases j <;> simp only [restore, Function.comp_def, Option.elim_none,
      Option.elim_some, R]
    all_goals ring
  rw [hsource] at he
  conv at he => lhs; lhs; equals fun q j => j.elim (Z none q.2) (fun i =>
    Z (some i) q.1 + (covariance (Z (some i)) (Z none) P / v) *
      (Z none q.2 - Z none q.1)) =>
    funext q j
    cases j <;> simp only [restore, Function.comp_def, Option.elim_none,
      Option.elim_some, R, a]
    all_goals ring
  exact he.symm

/-! The translated Gaussian decomposition of the one-insertion tail estimate, retaining the
correlated equator pin. The residual lateral family is independent of the pin. The radial Brownian
motion is independent of their entire joint block. -/

/-- The pin variance is strictly positive throughout the compact-center geometry of the
one-insertion tail estimate. -/
theorem offCenter_pin_variance_pos (z : ℂ) (hz : 2 ≤ ‖z‖) :
    0 < 2 * Real.log ‖z‖ := by
  bound

/-! Exact local circle law after removing the off-center Gaussian origin.
The circle must stay in the translated unit disk; intersecting pairs of circles
are allowed, since the full circle potential `DOZZ.circleLogPotential` is retained. -/

/-- Circle coordinates whose closed circle lies in the unit disk. -/
abbrev localCircle := {p : ℂ × ℝ // ‖p.1‖ + Real.exp (-p.2) ≤ 1}

/-- Exterior pin potential for a circle, including a circle tangent to the equator. -/
theorem circle_pin_exterior (w : ℂ) (r : ℝ)
    (hw : Real.exp (-r) + 1 ≤ ‖w‖) :
    circleLogPotential ‖w‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ =
      Real.log ‖w‖ :=
  circleLogPotential_of_radii_le_distance _ _ hw

/-- Translated admissible circles stay outside the equator at an allowed insertion center. -/
theorem localCircle_exterior (z : ℂ) (hz : 2 ≤ ‖z‖) (p : localCircle) :
    Real.exp (-p.val.2) + 1 ≤ ‖z + p.val.1‖ := by
  have h := norm_sub_norm_le z (z + p.val.1)
  simp only [sub_add_cancel_left, norm_neg] at h
  linarith [p.property]

/-- Removing the same Gaussian origin from all translated circles cancels both pin terms. -/
theorem offCenter_unpinned_circle_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (p q : localCircle) :
    covariance (fun ω => Xc ω (z + p.val.1) p.val.2 - Xc ω z 0)
      (fun ω => Xc ω (z + q.val.1) q.val.2 - Xc ω z 0) P =
        -circleLogPotential ‖p.val.1 - q.val.1‖₊
          ⟨Real.exp (-p.val.2), Real.exp_pos _⟩
          ⟨Real.exp (-q.val.2), Real.exp_pos _⟩ := by
  let : IsProbabilityMeasure P := hX.1
  have hzpin := circle_pin_exterior z 0 (by simpa [neg_zero, Real.exp_zero, one_add_one_eq_two] using hz)
  have hp0 : circleLogPotential ‖p.val.1‖₊
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 := by
    simpa only [Real.log_one] using circleLogPotential_of_add_le (d := ‖p.val.1‖₊)
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ p.property
  have hq0 : circleLogPotential ‖q.val.1‖₊
      ⟨Real.exp (-q.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 := by
    simpa only [Real.log_one] using circleLogPotential_of_add_le (d := ‖q.val.1‖₊)
      ⟨Real.exp (-q.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ q.property
  rw [covariance_fun_sub_fun_sub (hc.2.1 _ _) (hc.2.1 _ _) (hc.2.1 _ _) (hc.2.1 _ _), covariance_comm (fun ω => Xc ω z 0)
      (fun ω => Xc ω (z + q.val.1) q.val.2)]
  simp only [neg_zero, Real.exp_zero] at hzpin
  rw [circleAverage_covariance P X Xc hX hc,
    circleAverage_covariance P X Xc hX hc (z + p.val.1) z,
    circleAverage_covariance P X Xc hX hc (z + q.val.1) z,
    offCenter_origin_variance X Xc hX hc z hz]
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left,
    neg_zero, Real.exp_zero, circle_pin_exterior _ _
      (localCircle_exterior z hz p), circle_pin_exterior _ _
      (localCircle_exterior z hz q), hzpin, hp0, hq0]
  ring

/-- The common covariance gives the logarithmic cutoff time as the local variance. -/
theorem local_circle_self_potential (p : localCircle) :
    -circleLogPotential ‖p.val.1 - p.val.1‖₊
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ = p.val.2 := by
  simp [sub_self, nnnorm_zero, circleLogPotential_zero, max_self, Real.log_exp, neg_neg]

/-! The literal Gaussian pin law used by copied-multiplier moment bounds. -/

theorem offCenter_pin_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) :
    HasLaw (fun ω => Xc ω z 0) (gaussianReal 0 (2*Real.log ‖z‖).toNNReal) P := by
  obtain ⟨hG,hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hg := hG.hasGaussianLaw_eval (z,(0 : ℝ))
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal, hm, ← covariance_self hg.aemeasurable,
    offCenter_origin_variance X Xc hX hc z hz]

/-! The first-order bound on the smooth off-center pin potential in the one-insertion tail
estimate. -/

/-- Logarithm has Lipschitz constant one when both arguments are at least one. -/
theorem abs_log_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have bound {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
      Real.log u - Real.log v ≤ |u - v| := by
    have hup := lt_of_lt_of_le zero_lt_one hu
    have hvp := lt_of_lt_of_le zero_lt_one hv
    refine le_of_eq_of_le (Real.log_div hup.ne' hvp.ne').symm ?_
    refine le_trans (Real.log_le_sub_one_of_pos (div_pos hup hvp)) ?_
    refine le_trans ?_ (div_le_self (abs_nonneg _) hv)
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (le_abs_self _) hvp.le)
    field_simp
  grind

/-- Uniform first-order pin correction on the unit insertion disk, including centers
at norm two. This is the quantitative covariance correction in source `boundY`. -/
theorem offCenter_pin_potential_bound (z u : ℂ)
    (hz : 2 ≤ ‖z‖) (hu : ‖u‖ ≤ 1) :
    |Real.log ‖z + u‖ - Real.log ‖z‖| ≤ ‖u‖ := by
  apply (abs_log_sub_le (by
    have h := norm_sub_norm_le z (z + u)
    simp only [sub_add_cancel_left, norm_neg] at h
    linarith) (by linarith)).trans
  simpa using abs_norm_sub_norm_le (z + u) z

/-! The independent pin copy for the actual translated circle field.
The correction vanishes to first order at the insertion center. -/

/-- The local circle/pin covariance consists of the pin variance and its smooth correction. -/
theorem offCenter_circle_pin_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (p : localCircle) :
    covariance (Xc · (z + p.val.1) p.val.2) (Xc · z 0) P =
      Real.log ‖z + p.val.1‖ + Real.log ‖z‖ := by
  have hp := circle_pin_exterior _ _
    (localCircle_exterior z hz p)
  have hzpin := circle_pin_exterior z 0
    (by simpa [neg_zero, Real.exp_zero, one_add_one_eq_two] using hz)
  have hp0 : circleLogPotential ‖p.val.1‖₊
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 := by
    simpa only [Real.log_one] using circleLogPotential_of_add_le (d := ‖p.val.1‖₊)
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ p.property
  rw [circleAverage_covariance P X Xc hX hc]
  simp only [add_sub_cancel_left, neg_zero, Real.exp_zero] at hzpin ⊢
  grind

/-- The unshifted local circle variance retains the exact exterior normalization. -/
theorem offCenter_circle_self_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (p : localCircle) :
    covariance (Xc · (z + p.val.1) p.val.2)
      (Xc · (z + p.val.1) p.val.2) P =
        p.val.2 + 2 * Real.log ‖z + p.val.1‖ := by
  rw [circleAverage_covariance P X Xc hX hc]
  simp only [sub_self, nnnorm_zero, circleLogPotential_zero, max_self, Real.log_exp,
    neg_neg, circle_pin_exterior _ _
      (localCircle_exterior z hz p)]
  ring

/-- Pointwise regression coefficient of the residual local field on the equator pin. -/
def localPinCoefficient (z x : ℂ) : ℝ :=
  (Real.log ‖z + x‖ - Real.log ‖z‖) / (2 * Real.log ‖z‖)

/-- Uniform first-order bound on the regression coefficient. -/
theorem local_pin_coefficient_bound (z x : ℂ)
    (hz : 2 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) :
    |localPinCoefficient z x| ≤ ‖x‖ / (2 * Real.log ‖z‖) := by
  unfold localPinCoefficient
  rw [abs_div, abs_of_pos (offCenter_pin_variance_pos z hz)]
  exact div_le_div_of_nonneg_right (offCenter_pin_potential_bound z x hz hx)
    (offCenter_pin_variance_pos z hz).le

/-! The independent pin copy at the level of weighted regularized masses. -/

/-- The copied local circle field used in the one-insertion tail estimate. -/
def copiedCircle {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ)
    (z : ℂ) (q : Ω × Ω) (p : localCircle) : ℝ :=
  Xc q.2 z 0 + (Xc q.1 (z + p.val.1) p.val.2 - Xc q.1 z 0) +
    localPinCoefficient z p.val.1 * (Xc q.2 z 0 - Xc q.1 z 0)

/-- The original translated circle law retains the pin-dependent variance. -/
theorem offCenter_circle_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (p : localCircle) :
    HasLaw (fun ω => Xc ω (z + p.val.1) p.val.2)
      (gaussianReal 0 (p.val.2 + 2 * Real.log ‖z + p.val.1‖).toNNReal) P := by
  obtain ⟨hG, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hg := hG.hasGaussianLaw_eval (z + p.val.1, p.val.2)
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, hm, ← covariance_self hg.aemeasurable,
    offCenter_circle_self_covariance P X Xc hX hc z hz p]

/-- The field replacement preserves every finite local circle vector. -/
theorem copied_circle_fdd_law
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun q : Ω × (ℂ × ℝ) => Xc q.1 q.2.1 q.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (p : ι → localCircle) :
    P.map (fun ω i => Xc ω (z + (p i).val.1) (p i).val.2) =
      (P.prod P).map (fun q i => copiedCircle Xc z q (p i)) := by
  /- Original translated circles and their pin have the same whole law after replacing
that pin by a copy and retaining the explicit small spatial correction. -/
  have offCenter_circle_pin_copy_law :
      P.map (fun ω (j : Option localCircle) => j.elim (Xc ω z 0)
          (fun p => Xc ω (z + p.val.1) p.val.2)) =
        (P.prod P).map (fun q j => j.elim (Xc q.2 z 0)
          (fun p => Xc q.2 z 0 + (Xc q.1 (z + p.val.1) p.val.2 - Xc q.1 z 0) +
            localPinCoefficient z p.val.1 * (Xc q.2 z 0 - Xc q.1 z 0))) := by
    let k : Option localCircle → ℂ × ℝ := fun j =>
      j.elim (z, 0) (fun p => (z + p.val.1, p.val.2))
    let Z : Option localCircle → Ω → ℝ := fun j ω => Xc ω (k j).1 (k j).2
    conv_lhs => lhs; equals (fun ω j => Z j ω) =>
      symm
      funext ω j
      cases j <;> rfl
    rw [gaussian_pin_copy_law P Z ((circleAverage_isGaussianProcess P X Xc hX hc).1.comp_right k) (by
      apply measurable_pi_iff.mpr
      intro j
      exact hm.comp (measurable_id.prodMk measurable_const)) (2 * Real.log ‖z‖)
      (offCenter_pin_variance_pos z hz).ne' (offCenter_origin_variance X Xc hX hc z hz)]
    congr 1
    funext q j
    cases j with
    | none => rfl
    | some p =>
      change Xc q.1 (z + p.val.1) p.val.2 +
        covariance (fun ω => Xc ω (z + p.val.1) p.val.2) (fun ω => Xc ω z 0) P /
          (2 * Real.log ‖z‖) * (Xc q.2 z 0 - Xc q.1 z 0) = _
      simp [offCenter_circle_pin_covariance P X Xc hX hc z hz p, Option.elim_some]
      unfold localPinCoefficient
      field_simp [(offCenter_pin_variance_pos z hz).ne',
        (Real.log_pos (by linarith)).ne']
      ring
  let S : Ω → Option localCircle → ℝ := fun ω j =>
    j.elim (Xc ω z 0) (fun p => Xc ω (z + p.val.1) p.val.2)
  let T : Ω × Ω → Option localCircle → ℝ := fun q j =>
    j.elim (Xc q.2 z 0) (copiedCircle Xc z q)
  have hS : Measurable S := by
    apply measurable_pi_iff.mpr
    intro j
    cases j with
    | none => measurability
    | some p => measurability
  have hT : Measurable T := by
    apply measurable_pi_iff.mpr
    intro j
    have h1 (x : ℂ) (r : ℝ) : Measurable (fun q : Ω × Ω => Xc q.1 x r) :=
      hm.comp (measurable_fst.prodMk (measurable_const (a := (x, r))))
    have h2 (x : ℂ) (r : ℝ) : Measurable (fun q : Ω × Ω => Xc q.2 x r) :=
      hm.comp (measurable_snd.prodMk (measurable_const (a := (x, r))))
    cases j with
    | none => exact h2 z 0
    | some p =>
      exact ((h2 z 0).add ((h1 _ _).sub (h1 z 0))).add
        (((h2 z 0).sub (h1 z 0)).const_mul _)
  let E : (Option localCircle → ℝ) → ι → ℝ := fun f i => f (some (p i))
  have hE : Measurable E := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have h := congrArg (fun μ => μ.map E)
    (offCenter_circle_pin_copy_law)
  change (P.map S).map E = ((P.prod P).map T).map E at h
  rw [Measure.map_map hE hS, Measure.map_map hE hT] at h
  exact h

/-! First-order control of the pin-copy correction after Wick normalization. -/

/-- A global exponential increment bound, valid without a smallness restriction. -/
theorem exp_sub_one_bound (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_nonneg t)
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero t)] at h
    nlinarith
  · have ht' := lt_of_not_ge ht
    rw [abs_of_neg ht', abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht'.le))]
    have h := Real.add_one_le_exp t
    have he : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- Size of the random coefficient multiplying the distance from the insertion center. -/
def pinCorrectionEnvelope (z : ℂ) (γ N Nbar : ℝ) : ℝ :=
  |γ| / (2 * Real.log ‖z‖) * |Nbar - N| + γ ^ 2

/-! Pin-copy Wick integral laws over the actual finite spatial reference measure. -/

/-- Wick normalization gives integrable sections over any finite spatial reference. -/
theorem ae_integrable_wick_finite
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : FiniteMeasure S)
    (W : Ω → S → ℝ) (v : S → ℝ≥0) (w : S → ℝ) (γ : ℝ)
    (hW : Measurable (fun p : Ω × S => W p.1 p.2))
    (hv : Measurable v) (hw : Measurable w)
    (hLaw : ∀ x, HasLaw (W · x) (gaussianReal 0 (v x)) P)
    (hw0 : ∀ x, 0 ≤ w x) (hwi : Integrable w (ν : Measure S)) :
    ∀ᵐ ω ∂P, Integrable (fun x => w x * Real.exp (γ*W ω x-γ^2/2*v x)) (ν : Measure S) := by
  have hmeasure :=
    congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize
  by_cases hm : ν.mass = 0
  · rw [hmeasure, hm, zero_smul]
    exact ae_of_all _ fun ω => integrable_zero_measure
  · filter_upwards [(ae_integrable_weighted_wick_sections (ν.normalize : Measure S) W v w γ hW hv hw hLaw hw0 (by
      rw [hmeasure] at hwi
      exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) ENNReal.coe_ne_top).mp hwi))] with ω hω
    exact hmeasure ▸ (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) ENNReal.coe_ne_top).mpr hω

/-- The entire finite vector of copied Wick integrals has the original field's law. -/
theorem offCenter_wick_copy_finite_law
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun q : Ω × (ℂ × ℝ) => Xc q.1 q.2.1 q.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (ν : FiniteMeasure S)
    (p : S → localCircle) (hp : Measurable p) (γ : ℝ)
    {m : ℕ} (w : Fin m → S → ℝ) (hw : ∀ j, Measurable (w j))
    (hw0 : ∀ j x, 0 ≤ w j x) (hwi : ∀ j, Integrable (w j) (ν : Measure S)) :
    P.map (fun ω j => ∫ x, w j x * Real.exp
      (γ * Xc ω (z + (p x).val.1) (p x).val.2 - γ ^ 2 / 2 *
        ((p x).val.2 + 2 * Real.log ‖z + (p x).val.1‖).toNNReal) ∂(ν : Measure S)) =
    (P.prod P).map (fun q j => ∫ x, w j x * Real.exp
      (γ * copiedCircle Xc z q (p x) - γ ^ 2 / 2 *
        ((p x).val.2 + 2 * Real.log ‖z + (p x).val.1‖).toNNReal) ∂(ν : Measure S)) := by
  /- The copied circle has the original scalar Gaussian law. -/
  have copied_circle_hasLaw (p : localCircle) :
      HasLaw (fun q => copiedCircle Xc z q p)
        (gaussianReal 0 (p.val.2 + 2 * Real.log ‖z + p.val.1‖).toNNReal) (P.prod P) := by
    have he := copied_circle_fdd_law (ι := Unit) P X Xc hX hc hm z hz (fun _ => p)
    have hmS : Measurable (fun ω (_ : Unit) => Xc ω (z + p.val.1) p.val.2) :=
      measurable_pi_iff.mpr fun _ => hm.comp (measurable_id.prodMk
        (measurable_const (a := (z + p.val.1, p.val.2))))
    have hmT : Measurable (fun q (_ : Unit) => copiedCircle Xc z q p) := by
      apply measurable_pi_iff.mpr
      intro i
      unfold copiedCircle
      have h1 (x : ℂ) (r : ℝ) : Measurable (fun q : Ω × Ω => Xc q.1 x r) :=
        hm.comp (measurable_fst.prodMk (measurable_const (a := (x, r))))
      have h2 (x : ℂ) (r : ℝ) : Measurable (fun q : Ω × Ω => Xc q.2 x r) :=
        hm.comp (measurable_snd.prodMk (measurable_const (a := (x, r))))
      exact ((h2 z 0).add ((h1 _ _).sub (h1 z 0))).add
        (((h2 z 0).sub (h1 z 0)).const_mul _)
    have he' := congrArg (fun μ => μ.map (fun f : Unit → ℝ => f ())) he
    rw [Measure.map_map (measurable_pi_apply ()) hmS,
      Measure.map_map (measurable_pi_apply ()) hmT] at he'
    exact ⟨((measurable_pi_apply ()).comp hmT).aemeasurable,
      he'.symm.trans (offCenter_circle_hasLaw P X Xc hX hc z hz p).map_eq⟩
  let : IsProbabilityMeasure P := hX.1
  let U : Ω → S → ℝ := fun ω x => Xc ω (z + (p x).val.1) (p x).val.2
  let V : Ω × Ω → S → ℝ := fun q x => copiedCircle Xc z q (p x)
  let v : S → ℝ≥0 := fun x => ((p x).val.2 + 2 * Real.log ‖z + (p x).val.1‖).toNNReal
  have hpv : Measurable (fun x => (p x).val) := measurable_subtype_coe.comp hp
  have hU : Measurable (fun q : Ω × S => U q.1 q.2) :=
    hm.comp (measurable_fst.prodMk
      ((measurable_const.add (hpv.fst.comp measurable_snd)).prodMk
        (hpv.snd.comp measurable_snd)))
  have hV : Measurable (fun q : (Ω × Ω) × S => V q.1 q.2) := by
    unfold V copiedCircle
    have h1 : Measurable (fun q : (Ω × Ω) × S => Xc q.1.1 z 0) :=
      hm.comp (measurable_fst.fst.prodMk (measurable_const (a := (z, 0))))
    have h2 : Measurable (fun q : (Ω × Ω) × S => Xc q.1.2 z 0) :=
      hm.comp (measurable_fst.snd.prodMk (measurable_const (a := (z, 0))))
    refine (h2.add ((hU.comp ((measurable_fst.fst).prodMk measurable_snd)).sub h1)).add (Measurable.mul ?_ (h2.sub h1))
    unfold localPinCoefficient
    fun_prop
  have hv : Measurable v := by
    fun_prop
  let φ : Fin m → S → ℝ → ℝ := fun j x t => w j x * Real.exp (γ*t-γ^2/2*v x)
  have hφ (j : Fin m) : Measurable (fun q : S × ℝ => φ j q.1 q.2) := by
    fun_prop
  exact spatialIntegral_vector_law_of_fdd_finite ν U V φ hU hV hφ
    (fun j => ae_integrable_wick_finite ν U v (w j) γ hU hv (hw j)
      (fun x => offCenter_circle_hasLaw P X Xc hX hc z hz (p x))
      (hw0 j) (hwi j))
    (fun j => ae_integrable_wick_finite ν V v (w j) γ hV hv (hw j)
      (fun x => copied_circle_hasLaw (p x))
      (hw0 j) (hwi j))
    (fun r xs => copied_circle_fdd_law P X Xc hX hc hm z hz
      (fun i => p (xs i)))

/-! Gaussian moments for the spatial correction envelope in the one-insertion tail estimate.
The two pins may be correlated; the bound only uses their centered Gaussian marginals. -/

/-! Quantitative local variation of the multiplier on the domain of
`DOZZ.UniformPositiveC1Family`. -/

/-- Combining a linear multiplier bound with a first-order exponential correction retains
linear decay. This deterministic estimate is applied before the Gaussian moment bound. -/
theorem multiplier_exponential_variation
    (f f0 t L S D d : ℝ) (hf : |f - f0| ≤ L * d) (hf0 : |f0| ≤ S)
    (ht : |t| ≤ D * d) (hL : 0 ≤ L) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hD : 0 ≤ D) :
    |f * Real.exp t - f0| ≤ (L + S * D) * Real.exp D * d := by
  have htD := ht.trans (mul_le_of_le_one_right hD hd1)
  calc
    _ = |(f - f0) * Real.exp t + f0 * (Real.exp t - 1)| := by ring
    _ ≤ |(f - f0) * Real.exp t| + |f0 * (Real.exp t - 1)| := abs_add_le _ _
    _ = |f - f0| * Real.exp t + |f0| * |Real.exp t - 1| := by
      simp
    _ ≤ (L*d) * Real.exp D + S * (D * Real.exp D * d) := add_le_add
      (mul_le_mul hf (Real.exp_le_exp.mpr ((le_abs_self t).trans htD)) (Real.exp_nonneg _) (mul_nonneg hL hd))
      (mul_le_mul hf0 (by
        refine le_trans (exp_sub_one_bound t) ?_
        refine le_of_le_of_eq (mul_le_mul ht (Real.exp_le_exp.mpr htD)
          (Real.exp_nonneg _) (mul_nonneg hD hd)) ?_
        ring) (abs_nonneg _) ((abs_nonneg _).trans hf0))
    _ = _ := by ring

/-! The copied smooth multiplier of the one-insertion tail estimate, with the exterior reference
density included. -/

/-- The effective multiplier after copying the pin and removing the canonical Wick field. -/
def copiedMultiplier (z : ℂ) (γ N Nbar : ℝ)
    (F : ℂ → ℝ) (x : ℂ) : ℝ :=
  F (z + x) * Real.exp (-4 * Real.log ‖z‖) *
    Real.exp (γ * localPinCoefficient z x * (Nbar - N) -
      (γ ^ 2 + 4) * (Real.log ‖z + x‖ - Real.log ‖z‖))

/-- The combined pin and reference-density correction retains first-order spatial decay. -/
theorem copied_multiplier_exponent_bound (z x : ℂ) (γ N Nbar : ℝ)
    (hz : 2 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) :
    |γ * localPinCoefficient z x * (Nbar - N) -
      (γ ^ 2 + 4) * (Real.log ‖z + x‖ - Real.log ‖z‖)| ≤
      (pinCorrectionEnvelope z γ N Nbar + 4) * ‖x‖ := by
  have hp := offCenter_pin_potential_bound z x hz hx
  /- The correction exponent has a uniform linear bound on the unit insertion disk. -/
  have ht :
      |γ * localPinCoefficient z x * (Nbar - N) -
        γ ^ 2 * (Real.log ‖z + x‖ - Real.log ‖z‖)| ≤
        pinCorrectionEnvelope z γ N Nbar * ‖x‖ := by
    have hc := local_pin_coefficient_bound z x hz hx
    have hp := offCenter_pin_potential_bound z x hz hx
    refine le_trans (abs_sub _ _) ?_
    simp
    refine le_of_le_of_eq (b := |γ| * (‖x‖ / (2 * Real.log ‖z‖)) * |Nbar - N| + γ ^ 2 * ‖x‖) ?_ ?_
    · gcongr
    unfold pinCorrectionEnvelope; ring
  calc
    _ = |(γ * localPinCoefficient z x * (Nbar - N) -
        γ ^ 2 * (Real.log ‖z+x‖ - Real.log ‖z‖)) -
          4 * (Real.log ‖z+x‖ - Real.log ‖z‖)| := by ring
    _ ≤ |γ * localPinCoefficient z x * (Nbar - N) -
        γ ^ 2 * (Real.log ‖z+x‖ - Real.log ‖z‖)| +
          4 * |Real.log ‖z+x‖ - Real.log ‖z‖| := by
      grind
  linarith

/-- A `DOZZ.UniformPositiveC1Family` controls the complete copied multiplier by a Gaussian
 envelope times the distance, with the norm-two endpoint included. -/
theorem copied_multiplier_local_bound
    (K : Set ℂ) (Family : ℂ → Set (ℂ → ℝ))
    (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound)
    (z : ℂ) (hzK : z ∈ K) (hz : 2 ≤ ‖z‖) (F : ℂ → ℝ) (hF : F ∈ Family z)
    (γ N Nbar : ℝ) (x : ℂ) (hx : ‖x‖ ≤ min radius 1) :
    |copiedMultiplier z γ N Nbar F x - F z * Real.exp (-4 * Real.log ‖z‖)| ≤
      (derivBound + supBound * (pinCorrectionEnvelope z γ N Nbar + 4)) *
        Real.exp (pinCorrectionEnvelope z γ N Nbar + 4) * ‖x‖ := by
  /- The derivative bound in a `DOZZ.UniformPositiveC1Family` gives its stated linear local
variation, including points on the smaller closed ball. -/
  have uniform_family_local_variation (hx : ‖x‖ ≤ radius) : |F (z + x) - F z| ≤ derivBound * ‖x‖ := by
    obtain ⟨hr, _, _, _, h⟩ := hFamily
    obtain ⟨_, _, _, hc, hd⟩ := h z hzK F hF
    have hdiff := hc.differentiableOn (by norm_num)
    have hx' : z + x ∈ Metric.closedBall z radius := by
      simpa using hx
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (by
      intro w hw
      have hw' := Metric.closedBall_subset_ball (by linarith : radius < 2 * radius) hw
      exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw')) hd
      (convex_closedBall z radius) (Metric.mem_closedBall_self hr.le) hx'
    simpa using hb
  have hx1 := hx.trans (min_le_right _ _)
  have hb := multiplier_exponential_variation _ _
    _
    derivBound supBound _ _
    (uniform_family_local_variation (hx.trans (min_le_left _ _))) ((hFamily.2.2.2.2 z hzK F hF).2.1 z).2
    (copied_multiplier_exponent_bound z x γ N Nbar hz hx1)
    hFamily.2.2.1 (norm_nonneg _) hx1 (add_nonneg (add_nonneg
        (mul_nonneg (div_nonneg (abs_nonneg γ) (offCenter_pin_variance_pos z hz).le)
          (abs_nonneg _)) (sq_nonneg γ)) (by norm_num))
  conv_lhs => rhs; equals (F (z+x) * Real.exp (γ * localPinCoefficient z x * (Nbar-N) -
    (γ ^ 2 + 4) * (Real.log ‖z+x‖ - Real.log ‖z‖)) - F z) *
      Real.exp (-4 * Real.log ‖z‖) =>
    unfold copiedMultiplier; ring
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (by have hl := Real.log_nonneg (by linarith : 1 ≤ ‖z‖); nlinarith))).trans hb

/-! Parameter approximation of the copied Gaussian pin weight. -/

/-- A bounded exponential slope has an explicit parameter error envelope. -/
theorem exp_parameter_increment (b d a t u : ℝ)
    (ha : 0 ≤ a) (hb : |b| ≤ a) (htu : |t-u| ≤ 1) :
    |Real.exp (b*t+d) - Real.exp (b*u+d)| ≤
      a * Real.exp (a*(|t|+1)+|d|) * |t-u| := by
  have hδ : |b * (u-t)| ≤ a * |t-u| := by
    rw [abs_mul, abs_sub_comm u t]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  conv_lhs => rhs; equals Real.exp (b*t+d) * (1-Real.exp (b*(u-t))) =>
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 1
    ring_nf
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm 1]
  refine le_of_le_of_eq (b := Real.exp (a*|t|+|d|) * ((a*|t-u|) * Real.exp a)) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hδ (Real.exp_le_exp.mpr (hδ.trans (mul_le_of_le_one_right ha htu)))
      (Real.exp_nonneg _) (mul_nonneg ha (abs_nonneg _))) (Real.exp_nonneg _))
    exact mul_le_mul (Real.exp_le_exp.mpr (by
      have hbt : b*t ≤ a*|t| := (le_abs_self _).trans (by
        rw [abs_mul]; gcongr)
      linarith [le_abs_self d])) (exp_sub_one_bound _)
      (abs_nonneg _) (Real.exp_nonneg _)
  conv_rhs => arg 1; arg 2; arg 1; equals (a*|t|+|d|)+a => ring
  simp only [Real.exp_add]
  ring

/-! A bounded continuous extension of the local pin coefficient. -/

/-- Clip the globally continuous reference potential outside the insertion disk. -/
def boundedPinCoefficient (z : ℂ) : BoundedContinuousFunction ℂ ℝ :=
  let v := 2 * Real.log ‖z‖
  let b := 1 / |v|
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-b) (min b ((Real.log (normPlus (z+x))-Real.log ‖z‖)/v)))
    (continuous_const.max (continuous_const.min
      (((continuous_const.max (continuous_const.add continuous_id).norm).log
        (fun _ => by positivity)).sub continuous_const |>.div_const v))) b (fun x => by
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      have hb : 0 ≤ b := by dsimp [b]; positivity
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

/-- On the full closed unit disk this is exactly the local regression coefficient. -/
theorem bounded_pin_coefficient_eq (z x : ℂ) (hz : 2 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) :
    boundedPinCoefficient z x = localPinCoefficient z x := by
  have hv := offCenter_pin_variance_pos z hz
  have hcb :=
    (local_pin_coefficient_bound z x hz hx).trans (div_le_div_of_nonneg_right hx hv.le)
  change max (-(1 / |2 * Real.log ‖z‖|))
    (min (1 / |2 * Real.log ‖z‖|)
      ((Real.log (normPlus (z+x))-Real.log ‖z‖)/(2 * Real.log ‖z‖))) = _
  rw [abs_of_pos hv, show normPlus (z+x) = ‖z+x‖ by
    exact max_eq_right (by
    have h := norm_sub_norm_le z (z+x)
    simp only [sub_add_cancel_left, norm_neg] at h
    linarith)]
  erw [min_eq_right (abs_le.mp hcb).2, max_eq_right (abs_le.mp hcb).1]

/-! Uniform Gaussian correction moments over the compact insertion-center geometry. -/

/-! Finite moments of the complete first-order copied-multiplier envelope. -/

/-- The first-order coefficient is absorbed by a pure exponential of the pin correction. -/
theorem polynomial_pin_envelope_le (D d s : ℝ)
    (hD : 0 ≤ D) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    (d+s*(D+4))*Real.exp (D+4) ≤
      ((d+5*s)*Real.exp 4)*Real.exp (2*D) := by
  have he := Real.one_le_exp hD
  have hDe : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  calc
    _ ≤ ((d+5*s)*Real.exp D)*Real.exp (D+4) :=
      mul_le_mul_of_nonneg_right (by
        nlinarith only [(mul_le_mul_of_nonneg_left he hd),(mul_le_mul_of_nonneg_left hDe hs),(mul_le_mul_of_nonneg_left he (show 0 ≤ 4*s by positivity))]) (Real.exp_nonneg _)
    _ = _ := by
      simp_rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-! A fixed Gaussian envelope controls the complete copied error over compact centers. -/

theorem complete_envelope_gaussian_bound (z : ℂ) (γ N Nbar d s a : ℝ)
    (hz : 2 ≤ ‖z‖) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (ha : |γ|/(2*Real.log ‖z‖) ≤ a) :
    Real.exp (γ*Nbar-γ^2*Real.log ‖z‖) *
      ((d+s*(pinCorrectionEnvelope z γ N Nbar+4))*
        Real.exp (pinCorrectionEnvelope z γ N Nbar+4)) ≤
      ((d+5*s)*Real.exp (2*γ^2+4))*
        Real.exp ((|γ|+2*a)*(|Nbar|+|N|)) := by
  have hln : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ pinCorrectionEnvelope z γ N Nbar := by
    exact add_nonneg (mul_nonneg
      (div_nonneg (abs_nonneg _) (offCenter_pin_variance_pos z hz).le)
      (abs_nonneg _)) (sq_nonneg _)
  /- The correction exponent is dominated by absolute pin values with a fixed coefficient. -/
  have hD : pinCorrectionEnvelope z γ N Nbar ≤ a * (|Nbar| + |N|) + γ ^ 2 := by
    apply add_le_add _ le_rfl
    exact (mul_le_mul_of_nonneg_left (abs_sub Nbar N)
      (div_nonneg (abs_nonneg γ) (offCenter_pin_variance_pos z hz).le)).trans
      (mul_le_mul_of_nonneg_right ha (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hg : γ*Nbar ≤ |γ| *|Nbar| := by simpa using le_abs_self (γ*Nbar)
  have hn := mul_nonneg (abs_nonneg γ) (abs_nonneg N)
  have hsub := mul_nonneg (sq_nonneg γ) hln
  have hpoly := polynomial_pin_envelope_le _ d s hD0 hd hs
  have hcoef : 0 ≤ (d+5*s)*Real.exp 4 := by positivity
  calc
    _ ≤ Real.exp (γ*Nbar-γ^2*Real.log ‖z‖) *
        (((d+5*s)*Real.exp 4)*Real.exp (2*pinCorrectionEnvelope z γ N Nbar)) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
    _ = ((d+5*s)*Real.exp 4)*
        Real.exp (γ*Nbar-γ^2*Real.log ‖z‖+2*pinCorrectionEnvelope z γ N Nbar) := by
      rw [Real.exp_add]
      ring
    _ ≤ ((d+5*s)*Real.exp 4)*Real.exp (2*γ^2+(|γ|+2*a)*(|Nbar|+|N|)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoef
      linarith
    _ = _ := by
      simp_rw [Real.exp_add]
      ring

/-! Measurability of the literal extended-real singular insertion mass. -/

theorem localSingularMass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (F : ℂ → ℝ) (hF : Measurable F) (z : ℂ) (α : ℝ) :
    AEMeasurable (localSingularMass M F z γ α) P := by
  classical
  exact (Measure.measurable_lintegral (by
    apply Measurable.ite Metric.isOpen_ball.measurableSet
    · measurability
    · exact measurable_const)).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)

/-! Jointly measurable random weights against actual GMC versions. -/

/-- Random parameters may depend on the field. Extended-real integrals need no
integrability assumption, including at an insertion singularity. -/
theorem gmc_parameter_lintegral_aemeasurable
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (θ : Ω → V) (hθ : AEMeasurable θ P)
    (F : V × ℂ → ℝ≥0∞) (hF : Measurable F) :
    AEMeasurable (fun ω => ∫⁻ x, F (θ ω, x) ∂M ω) P := by
  obtain ⟨N, hNm, hNf, hMN⟩ :=
    equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  let Nf : Ω → FiniteMeasure ℂ := fun ω => ⟨N ω, hNf ω⟩
  have hNfm : Measurable Nf := Measurable.subtype_mk hNm
  have hm := (measurable_lintegral_finiteMeasure_parameter hF).comp_aemeasurable
    (hθ.prodMk hNfm.aemeasurable)
  change AEMeasurable (fun ω => ∫⁻ x, F (θ ω, x) ∂N ω) P at hm
  apply hm.congr
  filter_upwards [hMN] with ω hω
  rw [hω]

/-- The real integral of a nonnegative integrable random test is measurable on the
actual GMC version, even when its parameter is correlated with the field. -/
theorem gmc_parameter_integral_aemeasurable
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (θ : Ω → V) (hθ : AEMeasurable θ P)
    (F : V × ℂ → ℝ) (hF : Measurable F) (hF0 : ∀ v x, 0 ≤ F (v,x))
    (hFi : ∀ ω, Integrable (fun x => F (θ ω,x)) (M ω)) :
    AEMeasurable (fun ω => ∫ x, F (θ ω,x) ∂M ω) P := by
  have heq (ω : Ω) : (∫⁻ x, ENNReal.ofReal (F (θ ω,x)) ∂M ω).toReal =
      ∫ x, F (θ ω,x) ∂M ω := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi ω)
      (ae_of_all _ (hF0 _)), ENNReal.toReal_ofReal
        (integral_nonneg (fun x => hF0 _ x))]
  simpa [heq] using (gmc_parameter_lintegral_aemeasurable P X hX γ hγ hγ2 M hM
    θ hθ _ (ENNReal.measurable_ofReal.comp hF)).ennreal_toReal

/-! Exact lognormal prefactor moments for the one-insertion tail. The exponent after the
off-center Gaussian integration is the position exponent of `DOZZ.oneInsertionTailCoefficient`. -/

/-- The exact coefficient contributed by the Gaussian origin and the plane density.
This isolates the Gaussian integration step of the one-insertion tail argument, without assuming
a tail estimate. -/
theorem offCenter_prefactor_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ)
    (hN : HasGaussianLaw N P) (hmean : (∫ ω, N ω ∂P) = 0)
    (γ α Fz : ℝ) (hγ : γ ≠ 0) (hFz : 0 < Fz)
    (z : ℂ) (hz : z ≠ 0) (hvar : variance N P = 2 * Real.log ‖z‖) :
    (∫ ω, ((Fz * ‖z‖ ^ (-4 : ℝ)) *
      Real.exp (γ * N ω - γ ^ 2 * variance N P / 2)) ^
        reflectionExponent γ α ∂P) =
      ‖z‖ ^ (-4 * α * (Q γ - α)) * Fz ^ reflectionExponent γ α := by
  /- The power moment of a centered Gaussian Wick exponential with a positive amplitude. -/
  have gaussian_wick_power_moment (γ K p : ℝ) (hK : 0 < K) :
      (∫ ω, (K * Real.exp (γ * N ω - γ ^ 2 * variance N P / 2)) ^ p ∂P) =
        K ^ p * Real.exp (γ ^ 2 * variance N P * (p ^ 2 - p) / 2) := by
    have heq : (fun ω =>
        (K * Real.exp (γ * N ω - γ ^ 2 * variance N P / 2)) ^ p) =
        fun ω => (K ^ p * Real.exp (-p * γ ^ 2 * variance N P / 2)) *
          Real.exp ((p * γ) * N ω) := by
      funext ω
      rw [Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul]
      conv_lhs => arg 2; arg 1; equals -p * γ ^ 2 * variance N P / 2 + (p * γ) * N ω => ring
      rw [Real.exp_add]
      ring
    rw [heq, integral_const_mul, gaussian_centered_mgf P N hN hmean (p * γ), mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  have hn := norm_pos_iff.mpr hz
  let p := reflectionExponent γ α
  rw [gaussian_wick_power_moment γ
      _ p (mul_pos hFz (Real.rpow_pos_of_pos hn _)),
    hvar, Real.mul_rpow hFz.le (Real.rpow_pos_of_pos hn _).le, ← Real.rpow_mul hn.le,
    Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hn, mul_assoc, ← Real.exp_add]
  conv_lhs => rhs; rhs; equals Real.log ‖z‖ * (-4 * α * (Q γ - α)) =>
    rw [← show -4 * reflectionExponent γ α +
          γ ^ 2 * (reflectionExponent γ α ^ 2 - reflectionExponent γ α) =
        -4 * α * (Q γ - α) by
        unfold reflectionExponent Q
        field_simp
        ring]
    ring
  rw [mul_comm]

/-! The exact critical moment of the actual independent pin prefactor. -/

theorem actual_prefactor_critical_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ α f : ℝ) (hγ : γ ≠ 0) (hf : 0 < f) :
    (∫⁻ ω, ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
      Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))^reflectionExponent γ α ∂P).toReal =
        ‖z‖^(-4*α*(Q γ-α))*f^reflectionExponent γ α := by
  have hN := offCenter_pin_law P X Xc hX hc z hz
  have hm : (∫ ω, Xc ω z 0 ∂P) = 0 := by
    simpa using hN.integral_eq
  have hv : variance (Xc · z 0) P = 2*Real.log ‖z‖ := by
    simpa only [variance_id_gaussianReal,
      Real.coe_toNNReal _ (offCenter_pin_variance_pos z hz).le] using hN.variance_eq
  have hp : Measurable (fun ω => Xc ω z 0) :=
    (hc.1 0).comp (measurable_id.prodMk measurable_const)
  have he : Measurable (fun ω => ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
      Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))) :=
    (((hp.const_mul γ).sub_const _).exp.const_mul _).ennreal_ofReal
  have hfinite' (ω : Ω) : ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
      Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hf
      (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _))).ne'
  have hfinite (ω : Ω) : ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
      Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))^reflectionExponent γ α < ⊤ :=
    (ENNReal.rpow_ne_top_of_ne_zero (hfinite' ω) ENNReal.ofReal_ne_top).lt_top
  rw [← integral_toReal (he.aemeasurable.pow_const _) (ae_of_all _ hfinite)]
  simp_rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg hf.le (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_nonneg _))]
  have hvarterm : γ^2*variance (Xc · z 0) P/2 = γ^2*Real.log ‖z‖ := by rw [hv]; ring
  simpa [hvarterm] using offCenter_prefactor_moment P (fun ω => Xc ω z 0)
    hN.hasGaussianLaw hm γ α f hγ hf z (norm_ne_zero_iff.mp (ne_of_gt (by linarith : 0 < ‖z‖))) hv

/-! Nonnegative measurable representatives preserve finite extended-real moments. -/

theorem nonnegative_moment_version
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (J : Ω → ℝ≥0∞)
    (hJ : AEMeasurable J P) (hf : ∀ᵐ ω ∂P, J ω ≠ ⊤) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      f =ᵐ[P] (fun ω => (J ω).toReal) ∧
      ∀ p : ℝ, 0 ≤ p → (∫⁻ ω, J ω^p ∂P) < ⊤ →
        Integrable (f ·^p) P ∧
          (∫ ω, f ω^p ∂P) = (∫⁻ ω, J ω^p ∂P).toReal := by
  have hm := hJ.ennreal_toReal
  let g := hm.mk (fun ω => (J ω).toReal)
  let f := fun ω => max (g ω) 0
  have hfm : Measurable f := hm.measurable_mk.max measurable_const
  have hfg : f =ᵐ[P] (fun ω => (J ω).toReal) := by
    filter_upwards [hm.ae_eq_mk] with ω hω
    dsimp [f,g]
    rw [← hω,max_eq_left ENNReal.toReal_nonneg]
  refine ⟨f,hfm,fun ω => le_max_right _ _,hfg,?_⟩
  intro p hp hmean
  have he : (f ·^p) =ᵐ[P] (fun ω => (J ω^p).toReal) :=
    hfg.mono fun ω hω => by
      simp [hω, ENNReal.toReal_rpow]
  refine ⟨(integrable_mass_toReal_of_finite_expectation P (fun ω => J ω^p)
    (hJ.pow_const p) (hf.mono fun ω hω => (ENNReal.rpow_lt_top_of_nonneg hp hω).ne) hmean).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_toReal (hJ.pow_const p)
    (hf.mono fun ω hω => ENNReal.rpow_lt_top_of_nonneg hp hω)]

/-! Exact polar removal at a translated insertion. This is the measure-level
substitution preceding identification of the translated lateral chaos law. -/

/-- Logarithmic distance from an insertion; its value at the root is unused. -/
def translatedLogRadius (z x : ℂ) : ℝ := -Real.log ‖x - z‖

/-- Remove the inward radial Wick factor, including the off-center Gaussian origin.
The multiplier is retained on the plane before pushing to the radial coordinate. -/
def translatedPolarMeasure (γ N : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) (F : ℂ → ℝ) (z : ℂ) : Measure ℝ :=
  (M.withDensity (fun x => ENNReal.ofReal (F x) *
    (if x = z then 0 else ENNReal.ofReal
      (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
        γ * Q γ * |translatedLogRadius z x|))))).map
      (translatedLogRadius z)

/-- The translated radial map is measurable on the whole plane. -/
theorem measurable_translatedLogRadius (z : ℂ) :
    Measurable (translatedLogRadius z) := by
  unfold translatedLogRadius
  fun_prop

/-- Any measurable radial test integrates by the literal weighted pushforward formula. -/
theorem translatedPolar_lintegral (γ N : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) (F : ℂ → ℝ) (hF : Measurable F) (z : ℂ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, f t ∂translatedPolarMeasure γ N A M F z =
      ∫⁻ x, (ENNReal.ofReal (F x) *
        (if x = z then 0 else ENNReal.ofReal
          (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
            γ * Q γ * |translatedLogRadius z x|)))) *
          f (translatedLogRadius z x) ∂M := by
  /- The removal density is measurable for any measurable multiplier. -/
  have measurable_translatedPolarDensity :
      Measurable (fun x => ENNReal.ofReal (F x) *
        (if x = z then 0 else ENNReal.ofReal
          (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
            γ * Q γ * |translatedLogRadius z x|)))) := by
    apply (ENNReal.measurable_ofReal.comp hF).mul
    apply Measurable.ite (measurableSet_singleton z) measurable_const
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_const.add
          (A.continuous.measurable.comp (measurable_translatedLogRadius z)))).add
          ((continuous_abs.measurable.comp
            (measurable_translatedLogRadius z)).const_mul _)))
  unfold translatedPolarMeasure
  exact lintegral_map hf (measurable_translatedLogRadius z) ▸ lintegral_withDensity_eq_lintegral_mul M
    (measurable_translatedPolarDensity)
    (hf.comp (measurable_translatedLogRadius z))

/-- The actual singular mass is a drifted radial exponential integral against the
translated projected measure. The root is removed using atomlessness, rather than
altering the infinite insertion weight of `DOZZ.localSingularMass`. -/
theorem localSingularMass_translatedPolar
    (γ α N : ℝ) (A : TwoSidedPath) (M : Measure ℂ)
    (F : ℂ → ℝ) (hF : Measurable F) (z : ℂ) (hMz : M {z} = 0) :
    localSingularMass (fun _ => M) F z γ α () =
      ENNReal.ofReal (Real.exp (γ * N)) *
        ∫⁻ t, (if 0 < t then
          ENNReal.ofReal (Real.exp (γ * (A t - (Q γ - α) * t))) else 0)
          ∂translatedPolarMeasure γ N A M F z := by
  classical
  let f : ℝ → ℝ≥0∞ := fun t => if 0 < t then
    ENNReal.ofReal (Real.exp (γ * (A t - (Q γ - α) * t))) else 0
  rw [translatedPolar_lintegral γ N A M F hF z f (by
    apply Measurable.ite measurableSet_Ioi
    · fun_prop
    · exact measurable_const), ← lintegral_const_mul' (ENNReal.ofReal (Real.exp (γ * N)))
      (fun x => (ENNReal.ofReal (F x) *
        (if x = z then 0 else ENNReal.ofReal
          (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
            γ * Q γ * |translatedLogRadius z x|)))) *
              f (translatedLogRadius z x)) ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  have hne : ∀ᵐ x ∂M, x ≠ z := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using hMz
  filter_upwards [hne] with x hx
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have ht : 0 < translatedLogRadius z x ↔ x ∈ Metric.ball z 1 := by
    rw [translatedLogRadius, neg_pos, Real.log_neg_iff hd]
    simp only [Metric.mem_ball, dist_eq_norm]
  by_cases hb : x ∈ Metric.ball z 1
  · have htp := ht.mpr hb
    simp only [hb, hx, ite_true, ite_false, f, htp,
      abs_of_pos]
    have hpow : ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) =
        ENNReal.ofReal (‖x - z‖ ^ (-γ * α)) := ENNReal.ofReal_rpow_of_pos hd
    rw [hpow]
    symm
    trans ENNReal.ofReal (F x) *
      (ENNReal.ofReal (Real.exp (γ * N)) *
        ENNReal.ofReal (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
          γ * Q γ * translatedLogRadius z x)) *
        ENNReal.ofReal (Real.exp (γ *
          (A (translatedLogRadius z x) -
            (Q γ - α) * translatedLogRadius z x))))
    · ac_rfl
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    congr 2
    rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hd]
    congr 1
    unfold translatedLogRadius
    ring
  · grind

/-! Uniform moments of the complete copied error envelope. -/

theorem complete_envelope_moment_uniform_compact
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Set ℂ) (hK : IsCompact K) (hz : ∀ z ∈ K, 2 ≤ ‖z‖)
    (γ d s R : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ N Nbar : Ω → ℝ,
      HasGaussianLaw N P → HasGaussianLaw Nbar P →
      (∫ ω, N ω ∂P) = 0 → (∫ ω, Nbar ω ∂P) = 0 →
      variance N P = 2*Real.log ‖z‖ → variance Nbar P = 2*Real.log ‖z‖ →
      ∀ r : ℝ, 0 < r → r ≤ R →
        (∫⁻ ω, ENNReal.ofReal (Real.exp (γ*Nbar ω-γ^2*Real.log ‖z‖) *
          ((d+s*(pinCorrectionEnvelope z γ (N ω) (Nbar ω)+4))*
            Real.exp (pinCorrectionEnvelope z γ (N ω) (Nbar ω)+4))) ^ r ∂P) ≤ C := by
  /- Compact exterior centers give uniform pin variance and inverse-variance bounds. -/
  have compact_pin_parameters :
      ∃ v a : ℝ, 0 ≤ v ∧ 0 ≤ a ∧ ∀ z ∈ K,
        2 * Real.log ‖z‖ ≤ v ∧ |γ| / (2 * Real.log ‖z‖) ≤ a := by
    rcases K.eq_empty_or_nonempty with he | hn
    · exact ⟨0, 0, le_rfl, le_rfl, by simp [he]⟩
    obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
    refine ⟨2 * Real.log ‖zmax‖, |γ| / (2 * Real.log 2),
      (offCenter_pin_variance_pos zmax (hz zmax hzmax)).le,
      div_nonneg (abs_nonneg γ) (by positivity), ?_⟩
    intro z hzk
    have hlog2 := Real.log_le_log (by norm_num) (hz z hzk)
    have hlogmax :=
      Real.log_le_log (by linarith [hz z hzk]) (hmax hzk)
    exact ⟨by linarith, div_le_div_of_nonneg_left (abs_nonneg γ)
      (by positivity) (by linarith)⟩
  obtain ⟨v,a,hv,ha,hpar⟩ := compact_pin_parameters
  let L := (d+5*s)*Real.exp (2*γ^2+4)
  have hL : 0 ≤ L := by positivity
  let k := |γ|+2*a
  let G := ENNReal.ofReal (2*(Real.exp (v*(2*(R*k))^2/2)+Real.exp (v*(2*(R*k))^2/2)))
  let C := 1+ENNReal.ofReal L^R*G
  refine ⟨C,ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hR.le ENNReal.ofReal_ne_top)
      ENNReal.ofReal_lt_top⟩,?_⟩
  intro z hzk N Nb hN hNb hmN hmNb hvN hvNb r hr hrR
  let E := fun ω => ENNReal.ofReal (Real.exp (γ*Nb ω-γ^2*Real.log ‖z‖) *
    ((d+s*(pinCorrectionEnvelope z γ (N ω) (Nb ω)+4))*
      Real.exp (pinCorrectionEnvelope z γ (N ω) (Nb ω)+4)))
  have hpoint (ω : Ω) : E ω^R ≤ (ENNReal.ofReal L)^R*
      (ENNReal.ofReal (Real.exp ((R*k)*|Nb ω|))*ENNReal.ofReal (Real.exp ((R*k)*|N ω|))) := by
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (complete_envelope_gaussian_bound z γ (N ω) (Nb ω) d s a
        (hz z hzk) hd hs (hpar z hzk).2)) hR.le
    rw [ENNReal.ofReal_mul hL, ENNReal.mul_rpow_of_nonneg _ _ hR.le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h
    conv at h => rhs; rhs; rhs; rhs; equals (R*k)*|Nb ω|+(R*k)*|N ω| => ring
    conv at h => rhs; rhs; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact h
  refine le_trans (lintegral_mono fun ω =>
    weightedGrid_ennreal_rpow_le_one_add_rpow (E ω) hr hrR) ?_
  simp
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl (gaussian_product_lintegral_exp_abs_le P Nb N hNb hN hmNb hmN v v
    (by exact hvNb ▸ (hpar z hzk).1) (by exact hvN ▸ (hpar z hzk).1) (R*k))))
  apply add_le_add le_rfl
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal L^R*
        (ENNReal.ofReal (Real.exp ((R*k)*|Nb ω|))*ENNReal.ofReal (Real.exp ((R*k)*|N ω|))) ∂P :=
      lintegral_mono hpoint
    _ = _ := lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg hR.le ENNReal.ofReal_ne_top).ne

/-! Uniform positive moments of the literal independent pin prefactor. -/

theorem actual_prefactor_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (K : Set ℂ) (hK : IsCompact K) (hz : ∀ z ∈ K, 2 ≤ ‖z‖)
    (γ b R : ℝ) (hb : 0 ≤ b) (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ f : ℝ, 0 ≤ f → f ≤ b →
      ∀ r : ℝ, 0 < r → r ≤ R →
        (∫⁻ ω, ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
          Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))^r ∂P) ≤ C := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨C,hC,hbound⟩ := complete_envelope_moment_uniform_compact P
    K hK hz γ b 0 R hb le_rfl hR
  refine ⟨C,hC,?_⟩
  intro z hzk f hf hfb r hr hrR
  have hN := offCenter_pin_law P X Xc hX hc z (hz z hzk)
  have hm : (∫ ω, Xc ω z 0 ∂P) = 0 := by
    simpa using hN.integral_eq
  have hv : variance (Xc · z 0) P = 2*Real.log ‖z‖ := by
    simpa only [variance_id_gaussianReal,
      Real.coe_toNNReal _ (offCenter_pin_variance_pos z (hz z hzk)).le] using hN.variance_eq
  apply le_trans (lintegral_mono fun ω => ?_) (hbound z hzk _ _ hN.hasGaussianLaw hN.hasGaussianLaw hm hm hv hv r hr hrR)
  apply ENNReal.rpow_le_rpow _ hr.le
  apply ENNReal.ofReal_le_ofReal
  have hn : ‖z‖^(-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hz z hzk]) (by norm_num)
  have hD : pinCorrectionEnvelope z γ (Xc ω z 0) (Xc ω z 0) = γ^2 := by
    simp [pinCorrectionEnvelope, sub_self, abs_zero, mul_zero, zero_add]
  simp only [zero_mul,add_zero,hD]
  calc
    _ ≤ b*Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖) :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hf hn).trans hfb) (Real.exp_nonneg _)
    _ ≤ (b*Real.exp (γ^2+4))*Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr (by positivity))) (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

end DOZZ.Proofs
