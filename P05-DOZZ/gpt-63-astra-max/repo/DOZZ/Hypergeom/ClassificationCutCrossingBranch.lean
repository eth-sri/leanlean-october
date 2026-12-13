/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionMidpointDerivatives
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter Set Topology

/-! The characterization of the principal family forces the Gauss equation on the cut plane. -/

private theorem gaussSlitPlane_isOpen : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

private theorem gaussCutPlane_isPreconnected : IsPreconnected gaussCutPlane := by
  exact gaussCutPlane_starConvex.isPathConnected (by norm_num [gaussCutPlane]) |>.isConnected.isPreconnected

/-- A family characterized by its ordinary-series germ solves the Gauss equation on the common
principal cut plane. The local series equation is extended by analytic uniqueness. -/
theorem gauss_family_holomorphicOperator_eq_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -n) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (H a b c) z = 0 := by
  let f := H a b c
  let g : ℂ → ℂ := ordinaryHypergeometric a b c
  have hchar := hH a b c hc
  have hF := hchar.1.analyticOnNhd gaussSlitPlane_isOpen
  have hF'' := hF.deriv.deriv
  have hresAnalytic : AnalyticOnNhd ℂ
      (fun z => gaussHolomorphicOperator a b c f z) gaussCutPlane := by
    intro z hz
    have hfz := hF z (gaussCutPlane_subset_gaussSlitPlane hz)
    dsimp [gaussHolomorphicOperator]
    fun_prop
  have hEq : (Metric.ball 0 1).EqOn f g := by
    intro z hz
    exact hchar.2 z (by simpa using hz)
  have hEq' :=
    hEq.deriv Metric.isOpen_ball
  have hresZeroDisk : ∀ z ∈ Metric.ball 0 1,
      gaussHolomorphicOperator a b c f z = 0 := by
    intro z hz
    have h := ordinaryHypergeometric_gaussEquation_on_unitDisk a b c hc z ?_
    · simpa [f, g, gaussHolomorphicOperator, hEq hz, hEq' hz, hEq'.deriv Metric.isOpen_ball hz] using h
    · simpa using hz
  have hzeroNear : (gaussHolomorphicOperator a b c f) =ᶠ[𝓝 (1 / 2)]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : 0 < (1 : ℝ) / 4)]
      with z hz
    apply hresZeroDisk z
    have hdist := Metric.mem_ball.mp hz
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    refine lt_of_le_of_lt (b := ‖z - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖) ?_ ?_
    · simpa using norm_add_le (z - (1 / 2 : ℂ)) (1 / 2 : ℂ)
    trans 1 / 4 + 1 / 2
    · rw [dist_eq_norm] at hdist; linarith
    norm_num
  have hresZero :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hresAnalytic
      (by fun_prop) gaussCutPlane_isPreconnected (by norm_num [gaussCutPlane]) hzeroNear
  assumption

/-! The unpowered local solution at one solves the Gauss equation by reflection. -/

private theorem gaussSlitPlane_isOpen_for_basis : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

/-- The powered second local solution at zero solves the Gauss equation. -/
theorem gaussFPlus_holomorphicOperator_eq_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussFPlus H a b c) z = 0 := by
  let δ := 1 - c
  let A := a - c + 1
  let B := b - c + 1
  let C := 2 - c
  let P : ℂ → ℂ := (· ^ δ)
  let P₁ : ℂ → ℂ := (δ * · ^ (δ - 1))
  let P₂ : ℂ → ℂ := (δ * (δ - 1) * · ^ (δ - 2))
  let G := H A B C
  let F := gaussFPlus H a b c
  have hCfree := two_sub_parameter_ne_nat_neg hc
  have hGanalytic : AnalyticOnNhd ℂ G gaussSlitPlane := by
    simpa [G] using (hH A B C hCfree).1.analyticOnNhd gaussSlitPlane_isOpen_for_basis
  have hGanalytic₁ := hGanalytic.deriv
  have hPdiff : DifferentiableOn ℂ P gaussCutPlane := by
    exact differentiableOn_id.cpow_const gaussCutPlane_subset_Complex_slitPlane
  have hP₁diff : DifferentiableOn ℂ P₁ gaussCutPlane := by
    exact (differentiableOn_const δ).mul
      (differentiableOn_id.cpow_const gaussCutPlane_subset_Complex_slitPlane)
  have hP₁eq : gaussCutPlane.EqOn (deriv P) P₁ := by
    intro z hz
    have hzslit := gaussCutPlane_subset_Complex_slitPlane hz
    simpa [P, P₁] using (Complex.deriv_cpow_const hzslit)
  have hP₂eq : gaussCutPlane.EqOn (deriv P₁) P₂ := by
    intro z hz
    have hzslit := gaussCutPlane_subset_Complex_slitPlane hz
    rw [deriv_const_mul_field, Complex.deriv_cpow_const hzslit, show δ - 1 - 1 = δ - 2 by ring]
    ring
  have hF₁eq : gaussCutPlane.EqOn (deriv F)
      (fun z => P₁ z * G z + P z * deriv G z) := by
    intro z hz
    have hPAt :=
      (hPdiff z hz).differentiableAt (gaussCutPlane_isOpen.mem_nhds hz)
    have hzslit := gaussCutPlane_subset_gaussSlitPlane hz
    have hGAt := (hGanalytic z hzslit).differentiableAt
    erw [(hPAt.hasDerivAt.mul hGAt.hasDerivAt).deriv, hP₁eq hz]
  intro z hz
  have hz0 := (gaussCutPlane_subset_regularPlane hz).1
  have hzslit := gaussCutPlane_subset_gaussSlitPlane hz
  have hP₁val : P₁ z = δ * P z / z := by
    simp only [P₁, P]
    conv_lhs => arg 2; equals z ^ δ / z => simpa using Complex.cpow_sub δ 1 hz0
    ring
  have hP₂val : P₂ z = δ * (δ - 1) * P z / z ^ 2 := by
    simp [P₂, P,
      congrArg (fun x : ℂ => δ * (δ - 1) * x) (by simpa using Complex.cpow_sub δ 2 hz0)]
    ring
  have hEqOp : gaussHolomorphicOperator a b c F z =
      P z * gaussHolomorphicOperator A B C G z := by
    rw [gaussHolomorphicOperator, gaussHolomorphicOperator, hF₁eq.deriv gaussCutPlane_isOpen hz]
    conv_lhs => arg 1; arg 1; arg 2; equals P₂ z * G z + P₁ z * deriv G z + P₁ z * deriv G z + P z * deriv (deriv G) z =>
      have hleft := ((hP₁diff z hz).differentiableAt (gaussCutPlane_isOpen.mem_nhds hz)).hasDerivAt.mul (hGanalytic z hzslit).differentiableAt.hasDerivAt
      have hright := ((hPdiff z hz).differentiableAt (gaussCutPlane_isOpen.mem_nhds hz)).hasDerivAt.mul (hGanalytic₁ z hzslit).differentiableAt.hasDerivAt
      have hleft' := (hleft.add hright).deriv
      rw [hP₂eq hz, hP₁eq hz] at hleft'
      conv_lhs => lhs; equals P * deriv G + P₁ * G =>
        funext w
        change _ =
          P w * deriv G w + P₁ w * G w
        ring
      rw [add_comm, hleft']
      ring
    rw [hF₁eq hz, show F z = P z * G z by
      rfl, hP₁val, hP₂val]
    simp only [hP₁val, A, B, C, δ]
    field_simp [hz0]
    ring_nf
  rw [hEqOp]
  simp [gauss_family_holomorphicOperator_eq_zero hH A B C hCfree z hz, G, A, B, C]

/-- The powered second local solution at one solves the Gauss equation by reflection. -/
theorem gaussGPlus_holomorphicOperator_eq_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussGPlus H a b c) z = 0 := by
  let c₀ := 1 + a + b - c
  let A := a - c₀ + 1
  let B := b - c₀ + 1
  let C := 2 - c₀
  let P : ℂ → ℂ := (· ^ (1 - c₀))
  let g := gaussFPlus H a b c₀
  let f := gaussGPlus H a b c
  have hc₀ : ∀ n : ℤ, c₀ ≠ n := by
    intro n heq
    exact hδ (1 - n) (by
      conv_lhs => equals 1 - c₀ => dsimp [c₀]; ring
      rw [heq]
      push_cast
      ring)
  have hchar := hH A B C (two_sub_parameter_ne_nat_neg hc₀)
  have hganalytic : AnalyticOnNhd ℂ g gaussCutPlane := by
    refine AnalyticOnNhd.mul ?_ ((hchar.1.analyticOnNhd gaussSlitPlane_isOpen_for_basis).mono
      gaussCutPlane_subset_gaussSlitPlane)
    exact analyticOnNhd_id.cpow analyticOnNhd_const
      (fun z hz => gaussCutPlane_subset_Complex_slitPlane hz)
  have hmap (z : ℂ) := (hasDerivAt_id z).const_sub 1
  have hident : f = (fun z => g (1 - z)) := by
    funext z
    change (1 - z) ^ (c - a - b) * H (c - b) (c - a) (1 + c - a - b) (1 - z) =
      (1 - z) ^ (1 - c₀) * H (a - c₀ + 1) (b - c₀ + 1) (2 - c₀) (1 - z)
    have he : c - a - b = 1 - c₀ := by dsimp [c₀]; ring
    have ha : c - b = a - c₀ + 1 := by dsimp [c₀]; ring
    have hb : c - a = b - c₀ + 1 := by dsimp [c₀]; ring
    rw [he, ha, hb]
    dsimp [c₀]; ring
  have hderivEq : gaussCutPlane.EqOn (deriv f) (fun z => -deriv g (1 - z)) := by
    intro z hz
    have hw := one_sub_gaussCutPlane_subset_gaussCutPlane hz
    have hcomp := (hganalytic (1 - z) hw).differentiableAt.hasDerivAt.comp z (hmap z)
    rw [hident]
    simpa [Function.comp_def, mul_comm] using hcomp.deriv
  have hderiv₂Eq : gaussCutPlane.EqOn (deriv (deriv f))
      (fun z => deriv (deriv g) (1 - z)) := by
    intro z hz
    have hw := one_sub_gaussCutPlane_subset_gaussCutPlane hz
    refine Eq.trans (hderivEq.deriv gaussCutPlane_isOpen hz) ?_
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using ((hganalytic.deriv (1 - z) hw).differentiableAt.hasDerivAt.comp z (hmap z)).neg.deriv
  intro z hz
  let w := 1 - z
  rw [show gaussHolomorphicOperator a b c f z =
      gaussHolomorphicOperator a b c₀ g w by
    rw [gaussHolomorphicOperator, gaussHolomorphicOperator,
      hderiv₂Eq hz, hderivEq hz, hident]
    dsimp [w, c₀]
    ring]
  apply gaussFPlus_holomorphicOperator_eq_zero hH a b c₀ hc₀ w
  simpa [w] using
  one_sub_gaussCutPlane_subset_gaussCutPlane hz

end DOZZ.Proofs

section

/-! Abel's identity and the endpoint normalization of the zero-basis Wronskian. -/

namespace DOZZ.Proofs

open Filter

private theorem gaussSlitPlane_isOpen_for_wronskians : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

private theorem gaussCutPlane_isOpen_for_wronskians : IsOpen gaussCutPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Ioo.preimage Complex.continuous_re)

/-- The zero-basis Wronskian has its explicit value on the principal cut plane. -/
theorem gaussFPlus_wronskian_identity
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    ∀ z ∈ gaussCutPlane,
      gaussFMinus H a b c z * deriv (gaussFPlus H a b c) z -
        deriv (gaussFMinus H a b c) z * gaussFPlus H a b c z =
          (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  let A : ℂ := a - c + 1
  let B : ℂ := b - c + 1
  let C : ℂ := 2 - c
  let e : ℂ := a + b - c + 1
  let f : ℂ → ℂ := H a b c
  let v : ℂ → ℂ := H A B C
  let p : ℂ → ℂ := (· ^ (1 - c))
  let q : ℂ → ℂ := fun z => (1 - z) ^ e
  let g : ℂ → ℂ := gaussFPlus H a b c
  let W : ℂ → ℂ := fun z => f z * deriv g z - deriv f z * g z
  let T : ℂ → ℂ := fun z => z ^ c * q z
  let S : ℂ → ℂ := fun z => T z * W z
  have hcNat : ∀ n : ℕ, c ≠ -n := by
    intro n heq
    apply hc (-n)
    exact heq.trans (by simp)
  have hfchar := hH a b c hcNat
  have hvchar := hH A B C (two_sub_parameter_ne_nat_neg hc)
  have hFanalyticSlit :=
    hfchar.1.analyticOnNhd gaussSlitPlane_isOpen_for_wronskians
  have hVanalyticSlit :=
    hvchar.1.analyticOnNhd gaussSlitPlane_isOpen_for_wronskians
  have hFanalytic := hFanalyticSlit.mono gaussCutPlane_subset_gaussSlitPlane
  have hVanalytic := hVanalyticSlit.mono gaussCutPlane_subset_gaussSlitPlane
  have hPanalytic : AnalyticOnNhd ℂ p gaussCutPlane := by
    exact analyticOnNhd_id.cpow analyticOnNhd_const
      (fun z hz => gaussCutPlane_subset_Complex_slitPlane hz)
  have hGanalytic : AnalyticOnNhd ℂ g gaussCutPlane := by
    exact hPanalytic.mul hVanalytic
  have hQanalytic : AnalyticOnNhd ℂ q gaussCutPlane := by
    exact (analyticOnNhd_const.sub analyticOnNhd_id).cpow analyticOnNhd_const
      (fun z hz => gaussCutPlane_subset_Complex_slitPlane
        (one_sub_gaussCutPlane_subset_gaussCutPlane hz))
  have hZanalytic : AnalyticOnNhd ℂ (· ^ c) gaussCutPlane := by
    exact analyticOnNhd_id.cpow analyticOnNhd_const
      (fun z hz => gaussCutPlane_subset_Complex_slitPlane hz)
  have hTanalytic : AnalyticOnNhd ℂ T gaussCutPlane := by
    exact hZanalytic.mul hQanalytic
  have hFanalytic₁ := hFanalytic.deriv
  have hGanalytic₁ := hGanalytic.deriv
  have hWanalytic : AnalyticOnNhd ℂ W gaussCutPlane := by
    exact (hFanalytic.mul hGanalytic₁).sub (hFanalytic₁.mul hGanalytic)
  have hSanalytic : AnalyticOnNhd ℂ S gaussCutPlane := by
    exact hTanalytic.mul hWanalytic
  have hPderiv : gaussCutPlane.EqOn (deriv p)
      ((1 - c) * · ^ (-c)) := by
    intro z hz
    simpa [p] using (Complex.deriv_cpow_const (c := 1 - c)
      (gaussCutPlane_subset_Complex_slitPlane hz))
  have hQderiv : gaussCutPlane.EqOn (deriv q)
      (fun z => -e * (1 - z) ^ (e - 1)) := by
    intro z hz
    have hws := gaussCutPlane_subset_Complex_slitPlane (one_sub_gaussCutPlane_subset_gaussCutPlane hz)
    have hcomp := (differentiableAt_id.cpow_const (c := e) hws).hasDerivAt.comp z ((hasDerivAt_id z).const_sub 1)
    simpa [Function.comp_def, Complex.deriv_cpow_const hws, mul_comm] using hcomp.deriv
  have hGderiv : gaussCutPlane.EqOn (deriv g)
      (fun z => (1 - c) * z ^ (-c) * v z + p z * deriv v z) := by
    intro z hz
    have hmul := (hPanalytic z hz).differentiableAt.hasDerivAt.mul (hVanalytic z hz).differentiableAt.hasDerivAt
    erw [hmul.deriv, hPderiv hz]
  have hWderiv : ∀ z ∈ gaussCutPlane,
      deriv W z = f z * deriv (deriv g) z - deriv (deriv f) z * g z := by
    intro z hz
    have hsub := ((hFanalytic z hz).differentiableAt.hasDerivAt.mul
      (hGanalytic₁ z hz).differentiableAt.hasDerivAt).sub ((hFanalytic₁ z hz).differentiableAt.hasDerivAt.mul
      (hGanalytic z hz).differentiableAt.hasDerivAt)
    conv_lhs => lhs; unfold W
    have hfun : (fun w => f w * deriv g w - deriv f w * g w) =
        f * deriv g - deriv f * g := by
      funext w
      rfl
    rw [hfun]
    rw [hsub.deriv]
    ring
  have hTderiv : ∀ z ∈ gaussCutPlane,
      deriv T z = c * z ^ (c - 1) * q z - e * z ^ c * (1 - z) ^ (e - 1) := by
    intro z hz
    have hmul := (hZanalytic z hz).differentiableAt.hasDerivAt.mul (hQanalytic z hz).differentiableAt.hasDerivAt
    conv_lhs => lhs; unfold T
    conv_lhs => lhs; equals (· ^ c) * q =>
      funext w
      rfl
    rw [hmul.deriv, Complex.deriv_cpow_const (gaussCutPlane_subset_Complex_slitPlane hz), hQderiv hz]
    ring
  have hAbel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv W z + (c - (a + b + 1) * z) * W z = 0 := by
    intro z hz
    simp [hWderiv z hz, W]
    have hFeq := gauss_family_holomorphicOperator_eq_zero hH a b c hcNat z hz
    have hGeq := gaussFPlus_holomorphicOperator_eq_zero hH a b c hc z hz
    dsimp [gaussHolomorphicOperator] at hFeq hGeq
    linear_combination (f z) * hGeq - (g z) * hFeq
  have hTscaled : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv T z = (c - (a + b + 1) * z) * T z := by
    intro z hz
    have hz0 := (gaussCutPlane_subset_regularPlane hz).1
    have hz1 := (gaussCutPlane_subset_regularPlane hz).2
    have hw0 : 1 - z ≠ 0 := by
      intro h
      apply hz1
      exact (sub_eq_zero.mp h).symm
    rw [hTderiv z hz, show z ^ (c - 1) = z ^ c / z by
      simpa using Complex.cpow_sub c 1 hz0]
    conv_lhs => rhs; rhs; rhs; equals (1 - z) ^ e / (1 - z) => simpa using Complex.cpow_sub e 1 hw0
    field_simp [hz0, hw0]
    ring
  have hSderivZero : gaussCutPlane.EqOn (deriv S) (fun _ => 0) := by
    intro z hz
    have hTAt := (hTanalytic z hz).differentiableAt
    have hWAt := (hWanalytic z hz).differentiableAt
    have hmul := hTAt.hasDerivAt.mul hWAt.hasDerivAt
    have hz0 := (gaussCutPlane_subset_regularPlane hz).1
    have hz1 := (gaussCutPlane_subset_regularPlane hz).2
    have hw0 : 1 - z ≠ 0 := by
      intro h
      apply hz1
      exact (sub_eq_zero.mp h).symm
    have hden : z * (1 - z) ≠ 0 := mul_ne_zero hz0 hw0
    have hmulzero : z * (1 - z) * deriv S z = 0 := by
      rw [show deriv S z = deriv T z * W z + T z * deriv W z by
        exact hmul.deriv]
      trans (z * (1 - z) * deriv T z) * W z +
        T z * (z * (1 - z) * deriv W z)
      · ring
      rw [hTscaled z hz]
      conv_lhs => arg 2; arg 2; equals -(c - (a + b + 1) * z) * W z => grind
      ring
    exact (mul_eq_zero.mp hmulzero).resolve_left hden
  have hconst : ∀ z ∈ gaussCutPlane, S z = S (1 / 2) := by
    intro z hz
    exact gaussCutPlane_isOpen.is_const_of_deriv_eq_zero
      (by
        rw [isPreconnected_iff_preconnectedSpace]
        infer_instance) hSanalytic.differentiableOn hSderivZero hz (by norm_num [gaussCutPlane])
  have hfzero : f 0 = 1 := by
    simpa using (hfchar.2 0 (by norm_num))
  have hvzero : v 0 = 1 := by
    simpa using (hvchar.2 0 (by norm_num))
  have h0slit : 0 ∈ gaussSlitPlane := by
    change _ ∨ _
    simp
  have hfcont := (hFanalyticSlit 0 h0slit).continuousAt
  have hvcont := (hVanalyticSlit 0 h0slit).continuousAt
  have hf'cont :=
    (hFanalyticSlit.deriv 0 h0slit).continuousAt
  have hv'cont :=
    (hVanalyticSlit.deriv 0 h0slit).continuousAt
  have hqcont : ContinuousAt q 0 := by
    exact (by fun_prop : ContinuousAt (fun z : ℂ => 1 - z) 0).cpow
      continuousAt_const (by simp)
  have hRcont : ContinuousAt
      (fun z => q z * ((1 - c) * f z * v z +
        z * (f z * deriv v z - deriv f z * v z))) 0 := by
    fun_prop
  have hRlim : Tendsto
      (fun z => q z * ((1 - c) * f z * v z +
        z * (f z * deriv v z - deriv f z * v z)))
      (nhdsWithin 0 gaussCutPlane) (nhds (1 - c)) := by
    have h := hRcont.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin 0 gaussCutPlane ≤ nhds 0)
    conv at h => arg 3; rhs; simp [q, hfzero, hvzero]
    exact h
  have hscaled : ∀ z ∈ gaussCutPlane,
      S z = q z * ((1 - c) * f z * v z +
        z * (f z * deriv v z - deriv f z * v z)) := by
    intro z hz
    have hz0 := (gaussCutPlane_subset_regularPlane hz).1
    have hgval : g z = z ^ (1 - c) * v z := by
      rfl
    have hpval : p z = z ^ (1 - c) := by
      rfl
    change z ^ c * q z * (f z * deriv g z - deriv f z * g z) = _
    rw [show deriv g z =
      (1 - c) * z ^ (-c) * v z + p z * deriv v z by
      exact hGderiv hz,
      hgval, hpval]
    trans q z * ((1 - c) * (z ^ c * z ^ (-c)) * f z * v z +
      (z ^ c * z ^ (1 - c)) *
        (f z * deriv v z - deriv f z * v z))
    · ring
    conv_lhs => rhs; lhs; lhs; lhs; rhs; simp [← Complex.cpow_add c (-c) hz0]
    conv_lhs => arg 2; arg 2; arg 1; equals z =>
      rw [← Complex.cpow_add c (1 - c) hz0]
      conv_lhs => rhs; ring
      simp
    ring
  have hlimS : Tendsto S (nhdsWithin 0 gaussCutPlane) (nhds (1 - c)) := by
    have hEq : S =ᶠ[nhdsWithin 0 gaussCutPlane]
        (fun z => q z * ((1 - c) * f z * v z +
          z * (f z * deriv v z - deriv f z * v z))) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hscaled z hz
    exact hRlim.congr' hEq.symm
  have hSvalue : S (1 / 2) = 1 - c := by
    have hzeroClosure : 0 ∈ closure gaussCutPlane := by
      apply Metric.mem_closure_iff.2
      intro ε hε
      let r := min ε 1 / 2
      have hrpos : 0 < r := by
        positivity
      have hrε : r < ε := by
        dsimp [r]
        have hmin : min ε 1 ≤ ε := min_le_left _ _
        linarith
      have hrone : r < 1 := by
        dsimp [r]
        have hmin : min ε 1 ≤ 1 := min_le_right _ _
        linarith
      refine ⟨r, ?_, ?_⟩
      · change _ ∨ _
        simp [hrpos, hrone]
      · simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hrpos] using hrε
    exact (tendsto_nhds_unique'
      (mem_closure_iff_nhdsWithin_neBot.mp hzeroClosure) (by
        have hEq : S =ᶠ[nhdsWithin 0 gaussCutPlane] (fun _ => S (1 / 2)) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact hconst z hz
        exact hlimS.congr' hEq) tendsto_const_nhds).symm
  intro z hz
  have hz0 := (gaussCutPlane_subset_regularPlane hz).1
  have hz1 := (gaussCutPlane_subset_regularPlane hz).2
  have hSval := hconst z hz
  rw [hSvalue] at hSval
  dsimp [S, T, W, q, f, g] at hSval ⊢
  have hzPowNe : z ^ c ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hwPowNe : (1 - z) ^ e ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by
      intro h
      apply hz1
      exact (sub_eq_zero.mp h).symm))
  have hprod : z ^ c * (1 - z) ^ e ≠ 0 := mul_ne_zero hzPowNe hwPowNe
  calc
    W z = (1 - c) / (z ^ c * (1 - z) ^ e) := (by
      apply (eq_div_iff hprod).2
      simpa [mul_assoc, mul_left_comm, mul_comm] using hSval)
    _ = (1 - c) * (z ^ c)⁻¹ * ((1 - z) ^ e)⁻¹ := by
      ring
  rw [Complex.cpow_neg, show (q z)⁻¹ = (1 - z) ^ (c - a - b - 1) by
    dsimp [q]
    conv_rhs => arg 2; equals -e =>
      symm
      dsimp [e]; ring
    rw [Complex.cpow_neg]]

/-- The one-basis Wronskian follows from the zero-basis identity by reflection. -/
theorem gaussGPlus_wronskian_identity
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∀ z ∈ gaussCutPlane,
      gaussGMinus H a b c z * deriv (gaussGPlus H a b c) z -
        deriv (gaussGMinus H a b c) z * gaussGPlus H a b c z =
          -(c - a - b) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  let c₀ := 1 + a + b - c
  let F := gaussFMinus H a b c₀
  let G := gaussFPlus H a b c₀
  let f := gaussGMinus H a b c
  let g := gaussGPlus H a b c
  have hc₀ : ∀ n : ℤ, c₀ ≠ n := by
    intro n heq
    apply hδ (1 - n)
    grind
  have hGident : g = (fun z => G (1 - z)) := by
    funext z
    change (1 - z) ^ (c - a - b) *
        H (c - b) (c - a) (1 + c - a - b) (1 - z) =
      (1 - z) ^ (1 - c₀) *
        H (a - c₀ + 1) (b - c₀ + 1) (2 - c₀) (1 - z)
    have hexp : c - a - b = 1 - c₀ := by dsimp [c₀]; ring
    have ha : c - b = a - c₀ + 1 := by dsimp [c₀]; ring
    have hb : c - a = b - c₀ + 1 := by dsimp [c₀]; ring
    rw [hexp, ha, hb]
    dsimp [c₀]; ring
  have hmap (z : ℂ) := (hasDerivAt_id z).const_sub 1
  have hFderiv : gaussCutPlane.EqOn (deriv f)
      (fun z => -deriv F (1 - z)) := by
    intro z hz
    have hw := one_sub_gaussCutPlane_subset_gaussCutPlane hz
    have hAt := (gaussFMinus_differentiableOn_cutPlane hH a b c₀ hc₀ (1 - z) hw).differentiableAt
      (gaussCutPlane_isOpen_for_wronskians.mem_nhds hw)
    trans deriv (fun w => F (1 - w)) z
    · rfl
    simpa [Function.comp_def, mul_comm] using (hAt.hasDerivAt.comp z (hmap z)).deriv
  have hGderiv : gaussCutPlane.EqOn (deriv g)
      (fun z => -deriv G (1 - z)) := by
    intro z hz
    have hw := one_sub_gaussCutPlane_subset_gaussCutPlane hz
    rw [hGident]
    simpa [Function.comp_def, mul_comm] using (((gaussFPlus_differentiableOn_cutPlane hH a b c₀ hc₀ (1 - z) hw).differentiableAt
      (gaussCutPlane_isOpen_for_wronskians.mem_nhds hw)).hasDerivAt.comp z (hmap z)).deriv
  intro z hz
  let w := 1 - z
  have hW := gaussFPlus_wronskian_identity hH a b c₀ hc₀ w (one_sub_gaussCutPlane_subset_gaussCutPlane hz)
  have hW' := hW
  have hfval : f z = F w := rfl
  calc
    f z * deriv g z - deriv f z * g z =
        F w * (-deriv G w) - (-deriv F w) * G w := by
          rw [hfval]
          conv_lhs => rhs; rhs; rw [hGident]
          rw [hGderiv hz, hFderiv hz]
    _ = -(F w * deriv G w - deriv F w * G w) := by ring
    _ = -(1 - c₀) * w ^ (-c₀) * (1 - w) ^ (c₀ - a - b - 1) := by
      rw [hW']
      ring
  grind

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-! A nonvanishing Wronskian gives a global basis of Gauss solutions. -/

/-- The Wronskian of two holomorphic Gauss solutions satisfies Abel's identity. -/
theorem gauss_pair_wronskian_abel
    (a b c : ℂ) (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f gaussCutPlane)
    (hg : AnalyticOnNhd ℂ g gaussCutPlane)
    (hfeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0)
    (hgeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) :
    ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv (fun w => f w * deriv g w - deriv f w * g w) z +
        (c - (a + b + 1) * z) *
          (f z * deriv g z - deriv f z * g z) = 0 := by
  have hWderiv : ∀ z ∈ gaussCutPlane,
      deriv (fun z => f z * deriv g z - deriv f z * g z) z = f z * deriv (deriv g) z - deriv (deriv f) z * g z := by
    intro z hz
    have hsub := ((hf z hz).differentiableAt.hasDerivAt.mul
      (hg.deriv z hz).differentiableAt.hasDerivAt).sub ((hf.deriv z hz).differentiableAt.hasDerivAt.mul
      (hg z hz).differentiableAt.hasDerivAt)
    change _ = _
    conv_lhs => lhs; equals f * deriv g - deriv f * g =>
      funext w
      rfl
    rw [hsub.deriv]
    ring
  intro z hz
  rw [hWderiv z hz]
  have hfeq := hfeq z hz
  have hgeq := hgeq z hz
  dsimp [gaussHolomorphicOperator] at hfeq hgeq
  linear_combination (f z) * hgeq - (g z) * hfeq

/-- On the principal cut plane, any solution is the unique constant linear combination of two
holomorphic solutions whose Wronskian never vanishes. -/
theorem gauss_two_solution_span_unique
    (a b c : ℂ) (f g : ℂ → ℂ)
    (hfDiff : DifferentiableOn ℂ f gaussCutPlane)
    (hgDiff : DifferentiableOn ℂ g gaussCutPlane)
    (hfeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0)
    (hgeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0)
    (hWne : ∀ z ∈ gaussCutPlane,
      f z * deriv g z - deriv f z * g z ≠ 0)
    (y : ℂ → ℂ) (hyDiff : DifferentiableOn ℂ y gaussCutPlane)
    (hyeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c y z = 0) :
    ∃! v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
      y z = v.1 * f z + v.2 * g z := by
  let W : ℂ → ℂ := fun z => f z * deriv g z - deriv f z * g z
  let A : ℂ → ℂ := fun z => y z * deriv g z - deriv y z * g z
  let B : ℂ → ℂ := fun z => f z * deriv y z - deriv f z * y z
  let α : ℂ → ℂ := fun z => A z / W z
  let β : ℂ → ℂ := fun z => B z / W z
  have hfAnalytic :=
    hfDiff.analyticOnNhd gaussCutPlane_isOpen
  have hgAnalytic :=
    hgDiff.analyticOnNhd gaussCutPlane_isOpen
  have hyAnalytic :=
    hyDiff.analyticOnNhd gaussCutPlane_isOpen
  have hf₁ := hfAnalytic.deriv
  have hg₁ := hgAnalytic.deriv
  have hy₁ := hyAnalytic.deriv
  have hWanalytic : AnalyticOnNhd ℂ W gaussCutPlane := by
    exact (hfAnalytic.mul hg₁).sub (hf₁.mul hgAnalytic)
  have hAanalytic : AnalyticOnNhd ℂ A gaussCutPlane := by
    exact (hyAnalytic.mul hg₁).sub (hy₁.mul hgAnalytic)
  have hBanalytic : AnalyticOnNhd ℂ B gaussCutPlane := by
    exact (hfAnalytic.mul hy₁).sub (hf₁.mul hyAnalytic)
  have hWabel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv W z +
        (c - (a + b + 1) * z) * W z = 0 := by
    intro z hz
    simpa [W] using gauss_pair_wronskian_abel a b c f g
      hfAnalytic hgAnalytic hfeq hgeq z hz
  have hAabel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv A z +
        (c - (a + b + 1) * z) * A z = 0 := by
    intro z hz
    simpa [A] using gauss_pair_wronskian_abel a b c y g
      hyAnalytic hgAnalytic hyeq hgeq z hz
  have hBabel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv B z +
        (c - (a + b + 1) * z) * B z = 0 := by
    intro z hz
    simpa [B] using gauss_pair_wronskian_abel a b c f y
      hfAnalytic hyAnalytic hfeq hyeq z hz
  have hWdiff := hWanalytic.differentiableOn
  have hAdiff := hAanalytic.differentiableOn
  have hBdiff := hBanalytic.differentiableOn
  have hαdiff : DifferentiableOn ℂ α gaussCutPlane := by
    fun_prop
  have hβdiff : DifferentiableOn ℂ β gaussCutPlane := by
    fun_prop
  have hαderivZero : gaussCutPlane.EqOn (deriv α) (fun _ => 0) := by
    intro z hz
    have hWAt := (hWanalytic z hz).differentiableAt
    have hquot := ((hAanalytic z hz).differentiableAt.hasDerivAt.div hWAt.hasDerivAt (hWne z hz)).deriv
    have hreg := gaussCutPlane_subset_regularPlane hz
    have hden :=
      mul_ne_zero hreg.1 (sub_ne_zero.mpr (Ne.symm hreg.2))
    have hnum : deriv A z * W z - A z * deriv W z = 0 := by
      have hmul : z * (1 - z) *
          (deriv A z * W z - A z * deriv W z) = 0 := by
        linear_combination (W z) * hAabel z hz - (A z) * hWabel z hz
      exact (mul_eq_zero.mp hmul).resolve_left hden
    change deriv (A / W) z = 0
    simp [hquot, hnum]
  have hβderivZero : gaussCutPlane.EqOn (deriv β) (fun _ => 0) := by
    intro z hz
    have hquot := ((hBanalytic z hz).differentiableAt.hasDerivAt.div (hWanalytic z hz).differentiableAt.hasDerivAt (hWne z hz)).deriv
    have hreg := gaussCutPlane_subset_regularPlane hz
    have hden :=
      mul_ne_zero hreg.1 (sub_ne_zero.mpr (Ne.symm hreg.2))
    have hnum : deriv B z * W z - B z * deriv W z = 0 := by
      exact (mul_eq_zero.mp (by
        linear_combination (W z) * hBabel z hz - (B z) * hWabel z hz)).resolve_left hden
    change deriv (B / W) z = 0
    simp [hquot, hnum]
  have hcutPre : IsPreconnected gaussCutPlane := by
    rw [isPreconnected_iff_preconnectedSpace]
    infer_instance
  have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hαconst : ∀ z ∈ gaussCutPlane, α z = α (1 / 2) := by
    intro z hz
    exact gaussCutPlane_isOpen.is_const_of_deriv_eq_zero
      hcutPre hαdiff hαderivZero hz hmid
  have hβconst : ∀ z ∈ gaussCutPlane, β z = β (1 / 2) := by
    intro z hz
    exact gaussCutPlane_isOpen.is_const_of_deriv_eq_zero
      hcutPre hβdiff hβderivZero hz hmid
  have hdecompose : ∀ z ∈ gaussCutPlane,
      y z = α z * f z + β z * g z := by
    intro z hz
    trans y z * W z / W z
    · trans y z * (W z / W z)
      · rw [div_self (hWne z hz), mul_one]
      ring
    trans (A z * f z + B z * g z) / W z
    · conv_rhs => arg 1; equals y z * W z =>
        dsimp [A, B, W]
        ring
    ring
  let v := (α (1 / 2), β (1 / 2))
  have hv : ∀ z ∈ gaussCutPlane, y z = v.1 * f z + v.2 * g z := by
    intro z hz
    rw [hdecompose z hz]
    rw [hαconst z hz, hβconst z hz]
  refine ⟨v, hv, ?_⟩
  intro v' hv'
  have hlinearDeriv (r s : ℂ) :
      deriv (fun z => r * f z + s * g z) (1 / 2) =
        r * deriv f (1 / 2) + s * deriv g (1 / 2) := by
    have hsum := ((hfAnalytic (1 / 2) hmid).differentiableAt.hasDerivAt.const_mul r).add ((hgAnalytic (1 / 2) hmid).differentiableAt.hasDerivAt.const_mul s)
    exact hsum.deriv
  have hmidDeriv (r s : ℂ)
      (hvalues : ∀ z ∈ gaussCutPlane, y z = r * f z + s * g z) :
      deriv y (1 / 2) = r * deriv f (1 / 2) + s * deriv g (1 / 2) := by
    have hEqOn : gaussCutPlane.EqOn y (fun z => r * f z + s * g z) := hvalues
    have hderiv := hEqOn.deriv gaussCutPlane_isOpen hmid
    exact Eq.trans hderiv (hlinearDeriv r s)
  have hE0 : (v'.1 - v.1) * f (1 / 2) + (v'.2 - v.2) * g (1 / 2) = 0 := by
    grind
  have hE1 : (v'.1 - v.1) * deriv f (1 / 2) +
      (v'.2 - v.2) * deriv g (1 / 2) = 0 := by
    trans (v'.1 * deriv f (1 / 2) + v'.2 * deriv g (1 / 2)) -
      (v.1 * deriv f (1 / 2) + v.2 * deriv g (1 / 2))
    · ring
    rw [← hmidDeriv _ _ hv', ← hmidDeriv v.1 v.2 hv]
    ring
  apply Prod.ext
  · grind
  · grind

/-- The zero-end local basis, including its Wronskian and global spanning property. -/
theorem gauss_local_basis_zero {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c : ℂ)
    (hc : ∀ n : ℤ, c ≠ n) :
    DifferentiableOn ℂ (gaussFMinus H a b c) gaussCutPlane ∧
    DifferentiableOn ℂ (gaussFPlus H a b c) gaussCutPlane ∧
    (∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c (gaussFMinus H a b c) z = 0 ∧
      gaussHolomorphicOperator a b c (gaussFPlus H a b c) z = 0 ∧
      gaussFMinus H a b c z * deriv (gaussFPlus H a b c) z -
        deriv (gaussFMinus H a b c) z * gaussFPlus H a b c z =
          (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1)) ∧
    (∀ y : ℂ → ℂ, DifferentiableOn ℂ y gaussCutPlane →
      (∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c y z = 0) →
      ∃! v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
        y z = v.1 * gaussFMinus H a b c z + v.2 * gaussFPlus H a b c z) := by
  have hFminusDiff := gaussFMinus_differentiableOn_cutPlane hH a b c hc
  have hFplusDiff := gaussFPlus_differentiableOn_cutPlane hH a b c hc
  /- The unpowered basis function at zero solves the Gauss equation on the common cut plane. -/
  have hFminusEq : ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussFMinus H a b c) z = 0 := by
    exact gauss_family_holomorphicOperator_eq_zero hH a b c (by
      intro n heq
      apply hc (-n)
      exact heq.trans (by simp))
  have hFplusEq := gaussFPlus_holomorphicOperator_eq_zero hH a b c hc
  have hW := gaussFPlus_wronskian_identity hH a b c hc
  refine ⟨hFminusDiff, hFplusDiff, ?_, ?_⟩
  · intro z hz
    grind
  · intro y hyDiff hyEq
    refine gauss_two_solution_span_unique a b c
      _ _
      hFminusDiff hFplusDiff hFminusEq hFplusEq ?_ y hyDiff hyEq
    intro z hz
    have hzreg := gaussCutPlane_subset_regularPlane hz
    have hw0 : 1 - z ≠ 0 := by
      intro he
      apply hzreg.2
      exact (sub_eq_zero.mp he).symm
    have hpowz : z ^ (-c) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hzreg.1)
    have hpoww : (1 - z) ^ (c - a - b - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hw0)
    have hcoeff : (1 - c) ≠ 0 := by
      intro he
      apply hc 1
      exact_mod_cast (sub_eq_zero.mp he).symm
    grind

/-- The one-end local basis, including its Wronskian and global spanning property. -/
theorem gauss_local_basis_one {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c : ℂ)
    (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    DifferentiableOn ℂ (gaussGMinus H a b c) gaussCutPlane ∧
    DifferentiableOn ℂ (gaussGPlus H a b c) gaussCutPlane ∧
    (∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c (gaussGMinus H a b c) z = 0 ∧
      gaussHolomorphicOperator a b c (gaussGPlus H a b c) z = 0 ∧
      gaussGMinus H a b c z * deriv (gaussGPlus H a b c) z -
        deriv (gaussGMinus H a b c) z * gaussGPlus H a b c z =
          -(c - a - b) * z ^ (-c) * (1 - z) ^ (c - a - b - 1)) ∧
    (∀ y : ℂ → ℂ, DifferentiableOn ℂ y gaussCutPlane →
      (∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c y z = 0) →
      ∃! v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
        y z = v.1 * gaussGMinus H a b c z + v.2 * gaussGPlus H a b c z) := by
  have hGminusDiff := gaussGMinus_differentiableOn_cutPlane hH a b c hδ
  have hGplusDiff := gaussGPlus_differentiableOn_cutPlane hH a b c hδ
  /- The reflected unpowered local solution at one solves the Gauss equation. -/
  have hGminusEq : ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussGMinus H a b c) z = 0 := by
    let c' := 1 + a + b - c
    let g := H a b c'
    let f := gaussGMinus H a b c
    have hc' := one_add_a_add_b_sub_c_ne_nat_neg hδ
    have hAnal := (hH a b c' hc').1.analyticOnNhd gaussSlitPlane_isOpen_for_basis
    have hmap (z : ℂ) := (hasDerivAt_id z).const_sub 1
    have hderivEq : gaussCutPlane.EqOn (deriv f) (fun z => -deriv g (1 - z)) := by
      intro z hz
      have hw := one_sub_gaussCutPlane_subset_gaussCutPlane hz
      have hcomp := (hAnal (1 - z) (gaussCutPlane_subset_gaussSlitPlane hw)).differentiableAt.hasDerivAt.comp z (hmap z)
      change deriv (fun w => g (1 - w)) z = -deriv g (1 - z)
      simpa [g, Function.comp_def, mul_comm] using hcomp.deriv
    have hderiv2Eq : gaussCutPlane.EqOn (deriv (deriv f))
        (fun z => deriv (deriv g) (1 - z)) := by
      intro z hz
      have hw := one_sub_gaussCutPlane_subset_gaussCutPlane hz
      have hcomp := (hAnal.deriv (1 - z) (gaussCutPlane_subset_gaussSlitPlane hw)).differentiableAt.hasDerivAt.comp z (hmap z)
      refine Eq.trans (hderivEq.deriv gaussCutPlane_isOpen hz) ?_
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hcomp.neg.deriv
    intro z hz
    let w := 1 - z
    have hEqOp : gaussHolomorphicOperator a b c f z =
        gaussHolomorphicOperator a b c' g w := by
      simp only [gaussHolomorphicOperator, hderiv2Eq hz, hderivEq hz, f, g, w, c', gaussGMinus]
      ring
    exact hEqOp ▸ gauss_family_holomorphicOperator_eq_zero hH a b c' hc' w (one_sub_gaussCutPlane_subset_gaussCutPlane hz)
  have hGplusEq := gaussGPlus_holomorphicOperator_eq_zero hH a b c hδ
  have hW := gaussGPlus_wronskian_identity hH a b c hδ
  refine ⟨hGminusDiff, hGplusDiff, ?_, ?_⟩
  · intro z hz
    grind
  · intro y hyDiff hyEq
    refine gauss_two_solution_span_unique a b c
      _ _
      hGminusDiff hGplusDiff hGminusEq hGplusEq ?_ y hyDiff hyEq
    intro z hz
    have hzreg := gaussCutPlane_subset_regularPlane hz
    have hw0 : 1 - z ≠ 0 := by
      intro he
      apply hzreg.2
      exact (sub_eq_zero.mp he).symm
    have hpowz : z ^ (-c) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hzreg.1)
    have hpoww : (1 - z) ^ (c - a - b - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hw0)
    have hcoeff : -(c - a - b) ≠ 0 := by
      intro he
      apply hδ 0
      exact_mod_cast (neg_eq_zero.mp he)
    grind

/-! The Cramer coefficients of a real Gauss PDE solution are antiholomorphic. -/

def gaussCramerWronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

def gaussCramerNumerator₁ (T : ℂ → ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (T z : ℂ) * deriv g z -
    wirtingerZ (fun w => (T w : ℂ)) z * g z

def gaussCramerNumerator₂ (T : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * wirtingerZ (fun w => (T w : ℂ)) z - deriv f z * (T z : ℂ)

def gaussCramerCoefficient₁ (T : ℂ → ℝ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  gaussCramerNumerator₁ T g z * (gaussCramerWronskian f g z)⁻¹

def gaussCramerCoefficient₂ (T : ℂ → ℝ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  gaussCramerNumerator₂ T f z * (gaussCramerWronskian f g z)⁻¹

/-- On the regular slit plane, the two Cramer coefficients of a real PDE solution have zero
`∂z` derivative. The proof uses the scalar PDE as a first-order system for `(T, ∂z T)`;
the numerator and the Wronskian then satisfy the same Abel equation. -/
theorem realGaussCramerCoefficients_wirtingerZ_eq_zero
    (a b c : ℝ) (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f gaussCutPlane)
    (hg : AnalyticOnNhd ℂ g gaussCutPlane)
    (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0)
    (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0)
    (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∀ z ∈ gaussCutPlane,
      DifferentiableAt ℝ (gaussCramerCoefficient₁ T f g) z ∧
        wirtingerZ (gaussCramerCoefficient₁ T f g) z = 0 ∧
      DifferentiableAt ℝ (gaussCramerCoefficient₂ T f g) z ∧
        wirtingerZ (gaussCramerCoefficient₂ T f g) z = 0 := by
  intro z hz
  have hzReg : z ∈ gaussRegularPlane := gaussCutPlane_subset_regularPlane hz
  let den := z * (1 - z)
  have hden : den ≠ 0 := by
    exact mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
  have hTAt : ContDiffAt ℝ 2 (fun w => (T w : ℂ)) z := by
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hT.1 z hzReg).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hzReg))
  let t₀ : ℂ → ℂ := fun w => T w
  let t₁ : ℂ → ℂ := wirtingerZ t₀
  let t₂ : ℂ → ℂ := wirtingerZ t₁
  have ht₀ : DifferentiableAt ℝ t₀ z := hTAt.differentiableAt (by norm_num)
  have ht₁ :=
    differentiableAt_wirtingerZ_of_contDiffAt_two hTAt
  have ht₀z : wirtingerZ t₀ z = t₁ z := rfl
  let pz := (z * (a + b + 1) - c) / den
  let qz := (a * b) / den
  have hPDE' :
      t₂ z + (c - z * (a + b + 1)) / den * t₁ z -
        (a * b) / den * t₀ z = 0 := by
    exact hT.2 z hzReg
  have ht₂ : t₂ z = pz * t₁ z + qz * t₀ z := by
    have hpz : pz = -((c - z * (a + b + 1)) / den) := by
      ring
    simp only [hpz, qz]
    linear_combination hPDE'
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  have hf₁At := (hf.deriv z hz).differentiableAt
  have hg₁At := (hg.deriv z hz).differentiableAt
  let A := gaussCramerNumerator₁ T g
  let B := gaussCramerNumerator₂ T f
  let W := gaussCramerWronskian f g
  have hAAt : DifferentiableAt ℝ A z := by
    exact (ht₀.mul (hg₁At.restrictScalars ℝ)).sub
      (ht₁.mul (hgAt.restrictScalars ℝ))
  have hBAt : DifferentiableAt ℝ B z := by
    exact ((hfAt.restrictScalars ℝ).mul ht₁).sub
      ((hf₁At.restrictScalars ℝ).mul ht₀)
  have hWAt : DifferentiableAt ℂ W z := by
    exact (hfAt.mul hg₁At).sub (hf₁At.mul hgAt)
  have hA_z : wirtingerZ A z = pz * A z := by
    have hA_sub := wirtingerZ_sub
      (ht₀.mul (hg₁At.restrictScalars ℝ))
      (ht₁.mul (hgAt.restrictScalars ℝ))
    trans (t₀ z * deriv (deriv g) z + deriv g z * t₁ z) -
      (t₁ z * deriv g z + g z * t₂ z)
    · trans wirtingerZ (fun w => t₀ w * deriv g w) z -
        wirtingerZ (fun w => t₁ w * g w) z
      · assumption
      rw [wirtingerZ_mul ht₀ (hg₁At.restrictScalars ℝ),
        wirtingerZ_mul ht₁ (hgAt.restrictScalars ℝ), ht₀z,
        wirtingerZ_eq_deriv_of_differentiableAt hg₁At,
        wirtingerZ_eq_deriv_of_differentiableAt hgAt]
    dsimp [A, gaussCramerNumerator₁, t₀, t₁]
    conv_lhs => arg 1; arg 1; arg 2; equals pz * deriv g z + qz * g z =>
      have h := hODEg z hz
      dsimp [gaussHolomorphicOperator] at h
      have hmul : den * deriv (deriv g) z =
          (z * (a + b + 1) - c) * deriv g z + (a * b) * g z := by
        dsimp [den]
        linear_combination h
      have hscaled : den * (pz * deriv g z + qz * g z) =
          (z * (a + b + 1) - c) * deriv g z + (a * b) * g z := by
        simp only [pz, qz]
        field_simp [hden]
      apply mul_left_cancel₀ hden
      exact Eq.trans hmul hscaled.symm
    rw [ht₂]
    ring
  have hB_z : wirtingerZ B z = pz * B z := by
    have hB_sub := wirtingerZ_sub
      ((hfAt.restrictScalars ℝ).mul ht₁)
      ((hf₁At.restrictScalars ℝ).mul ht₀)
    trans (f z * t₂ z + t₁ z * deriv f z) -
      (deriv f z * t₁ z + t₀ z * deriv (deriv f) z)
    · trans wirtingerZ (fun w => f w * t₁ w) z -
        wirtingerZ (fun w => deriv f w * t₀ w) z
      · assumption
      rw [wirtingerZ_mul (hfAt.restrictScalars ℝ) ht₁,
        wirtingerZ_mul (hf₁At.restrictScalars ℝ) ht₀, ht₀z,
        wirtingerZ_eq_deriv_of_differentiableAt hfAt,
        wirtingerZ_eq_deriv_of_differentiableAt hf₁At]
    dsimp [B, gaussCramerNumerator₂, t₀, t₁]
    rw [ht₂]
    conv_lhs => arg 2; arg 2; arg 2; equals pz * deriv f z + qz * f z =>
      have h := hODEf z hz
      dsimp [gaussHolomorphicOperator] at h
      have hmul : den * deriv (deriv f) z =
          (z * (a + b + 1) - c) * deriv f z + (a * b) * f z := by
        dsimp [den]
        linear_combination h
      have hscaled : den * (pz * deriv f z + qz * f z) =
          (z * (a + b + 1) - c) * deriv f z + (a * b) * f z := by
        simp only [pz, qz]
        field_simp [hden]
      apply mul_left_cancel₀ hden
      exact Eq.trans hmul hscaled.symm
    ring
  have hWderiv : deriv W z = pz * W z := by
    have habel : den * deriv W z +
        (c - (a + b + 1) * z) * W z = 0 := by
      exact gauss_pair_wronskian_abel _ b c f g hf hg hODEf hODEg z hz
    have hscaled : den * (pz * W z) =
        (z * (a + b + 1) - c) * W z := by
      simp only [pz]
      field_simp [hden]
    apply mul_left_cancel₀ hden
    exact Eq.trans (by
      dsimp [den] at habel ⊢
      linear_combination habel) hscaled.symm
  have hWne := hW z hz
  have hInvAt : DifferentiableAt ℂ (fun w => (W w)⁻¹) z := hWAt.inv hWne
  have hαAt : DifferentiableAt ℝ (gaussCramerCoefficient₁ T f g) z := by
    exact hAAt.mul (hInvAt.restrictScalars ℝ)
  have hβAt : DifferentiableAt ℝ (gaussCramerCoefficient₂ T f g) z := by
    exact hBAt.mul (hInvAt.restrictScalars ℝ)
  have hαz : wirtingerZ (gaussCramerCoefficient₁ T f g) z = 0 := by
    have hcancel (x : ℂ) :
        A z * (-(W z)⁻¹ ^ 2 * (x * W z)) + (W z)⁻¹ * (x * A z) = 0 := by
      field_simp [hWne]
      ring
    change wirtingerZ (fun w => A w * (W w)⁻¹) z = 0
    rw [wirtingerZ_mul hAAt (hInvAt.restrictScalars ℝ),
      hA_z, wirtingerZ_inv_of_differentiableAt hWAt hWne, hWderiv]
    exact hcancel pz
  have hβz : wirtingerZ (gaussCramerCoefficient₂ T f g) z = 0 := by
    have hcancel (x : ℂ) :
        B z * (-(W z)⁻¹ ^ 2 * (x * W z)) + (W z)⁻¹ * (x * B z) = 0 := by
      field_simp [hWne]
      ring
    change wirtingerZ (fun w => B w * (W w)⁻¹) z = 0
    rw [wirtingerZ_mul hBAt (hInvAt.restrictScalars ℝ),
      hB_z, wirtingerZ_inv_of_differentiableAt hWAt hWne, hWderiv]
    exact hcancel pz
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter
open scoped ComplexConjugate Topology

/-! A holomorphic second zero-basis solution across a disk centered on the negative cut. -/

/-- A fixed disk crossing the negative real cut but staying inside the unit disk. -/
def gaussNegativeCrossingDisk : Set ℂ := Metric.ball (-1 / 2 : ℂ) (1 / 4 : ℝ)

theorem gaussNegativeCrossingDisk_isOpen : IsOpen gaussNegativeCrossingDisk := Metric.isOpen_ball

theorem gaussNegativeCrossingDisk_real_bounds {z : ℂ}
    (hz : z ∈ gaussNegativeCrossingDisk) :
    -(3 / 4) < z.re ∧ z.re < -(1 / 4) := by
  have hdist : ‖z + (1 / 2)‖ < (1 / 4) := by
    change dist z (-1 / 2) < (1 / 4) at hz
    refine lt_of_eq_of_lt (b := ‖z - (-1 / 2)‖) ?_ ?_
    · ring
    simpa [dist_eq_norm] using hz
  have h := abs_lt.mp (by simpa using (Complex.abs_re_le_norm (z + (1 / 2))).trans_lt hdist)
  constructor <;> linarith

theorem gaussNegativeCrossingDisk_subset_gaussSlitPlane :
    gaussNegativeCrossingDisk ⊆ gaussSlitPlane := by
  intro z hz
  exact Or.inr ((gaussNegativeCrossingDisk_real_bounds hz).2.trans (by norm_num))

theorem neg_gaussNegativeCrossingDisk_subset_slitPlane :
    ∀ z ∈ gaussNegativeCrossingDisk, -z ∈ Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff]
  left
  have h := (gaussNegativeCrossingDisk_real_bounds hz).2
  simp only [Complex.neg_re]
  linarith

private theorem gaussSlitPlane_isOpen_cut_crossing : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

/-- The local logarithm branch used to cross the negative axis, with argument in `(0,2π)`.
It is holomorphic on the whole crossing disk because `-z` stays in the right half-plane. -/
def gaussNegativeCrossingSecond
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (-z) * (1 - c)) *
    Complex.exp ((Real.pi : ℂ) * Complex.I * (1 - c)) *
      H (a - c + 1) (b - c + 1) (2 - c) z

/-- The local continuation of the zero-basis Wronskian formula across the negative cut. -/
def gaussNegativeCrossingWronskianModel
    (a b c : ℂ) (z : ℂ) : ℂ :=
  (1 - c) * Complex.exp (Complex.log (-z) * (-c)) *
    Complex.exp ((Real.pi : ℂ) * Complex.I * (-c)) *
      Complex.exp (Complex.log (1 - z) * (c - a - b - 1))

theorem gaussNegativeCrossingSecond_analyticOnNhd
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    AnalyticOnNhd ℂ (gaussNegativeCrossingSecond H a b c)
      gaussNegativeCrossingDisk := by
  have hcNat : ∀ n : ℕ, c ≠ -n := by
    intro n heq
    apply hc (-n)
    exact heq.trans (by simp)
  have hCNat : ∀ n : ℕ, (2 - c) ≠ -n :=
    two_sub_parameter_ne_nat_neg hc
  have hchar := hH (a - c + 1) (b - c + 1) (2 - c) hCNat
  have hqD := (hchar.1.analyticOnNhd gaussSlitPlane_isOpen_cut_crossing).mono gaussNegativeCrossingDisk_subset_gaussSlitPlane
  have hNeg : AnalyticOnNhd ℂ (fun z => -z) gaussNegativeCrossingDisk := by
    fun_prop
  have hlog :=
    hNeg.clog neg_gaussNegativeCrossingDisk_subset_slitPlane
  have hexponent : AnalyticOnNhd ℂ
      (fun z => Complex.log (-z) * (1 - c)) gaussNegativeCrossingDisk :=
    hlog.mul analyticOnNhd_const
  have hexp := hexponent.cexp
  have hphase : AnalyticOnNhd ℂ
      (fun _ => Complex.exp (Real.pi * Complex.I * (1 - c)))
      gaussNegativeCrossingDisk := analyticOnNhd_const
  unfold gaussNegativeCrossingSecond
  fun_prop

private def gaussNegativeCrossingUpper : Set ℂ :=
  gaussNegativeCrossingDisk ∩ {z | 0 < z.im}

private theorem gaussNegativeCrossingUpper_isOpen : IsOpen gaussNegativeCrossingUpper := by
  apply gaussNegativeCrossingDisk_isOpen.inter
  exact isOpen_Ioi.preimage Complex.continuous_im

/-- The analytic continuation of the canonical zero-basis Wronskian is explicit and nowhere
zero throughout the disk crossing the negative real axis. -/
theorem gaussNegativeCrossing_wronskian_identity
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    ∀ z ∈ gaussNegativeCrossingDisk,
      gaussCramerWronskian (gaussFMinus H a b c)
        (gaussNegativeCrossingSecond H a b c) z =
          gaussNegativeCrossingWronskianModel a b c z := by
  let W := gaussCramerWronskian (gaussFMinus H a b c)
      (gaussNegativeCrossingSecond H a b c)
  have hF : AnalyticOnNhd ℂ (gaussFMinus H a b c) gaussNegativeCrossingDisk := by
    have hAnalytic := (hH a b c (by
      intro n heq
      apply hc (-n)
      exact heq.trans (by simp))).1.analyticOnNhd ((isOpen_compl_singleton.preimage Complex.continuous_im).union
        (isOpen_Iio.preimage Complex.continuous_re))
    exact hAnalytic.mono gaussNegativeCrossingDisk_subset_gaussSlitPlane
  have hG :=
    gaussNegativeCrossingSecond_analyticOnNhd hH a b c hc
  have hNeg : AnalyticOnNhd ℂ (fun z => -z) gaussNegativeCrossingDisk := by
    fun_prop
  have hlogNeg :=
    hNeg.clog neg_gaussNegativeCrossingDisk_subset_slitPlane
  have hOneSub : AnalyticOnNhd ℂ (1 - ·) gaussNegativeCrossingDisk := by
    fun_prop
  have hlogOneSub :=
    hOneSub.clog (by
        intro z hz
        rw [Complex.mem_slitPlane_iff]
        left
        have hzre := (gaussNegativeCrossingDisk_real_bounds hz).2
        simp only [Complex.sub_re, Complex.one_re]
        linarith)
  have hUpper : ∀ z ∈ gaussNegativeCrossingUpper, W z =
      gaussNegativeCrossingWronskianModel a b c z := by
    intro z hz
    have hEqOn : Set.EqOn (gaussNegativeCrossingSecond H a b c)
        (gaussFPlus H a b c) gaussNegativeCrossingUpper := by
      intro w hw
      simp [gaussNegativeCrossingSecond, gaussFPlus,
        ← complexCpow_eq_exp_log_neg_phase_upper hw.2]
    change gaussFMinus H a b c z *
        deriv (gaussNegativeCrossingSecond H a b c) z -
      deriv (gaussFMinus H a b c) z * gaussNegativeCrossingSecond H a b c z =
      _
    rw [hEqOn hz, hEqOn.deriv gaussNegativeCrossingUpper_isOpen hz,
      ((gauss_local_basis_zero hH a b c hc).2.2.1 z (Or.inl (ne_of_gt hz.2))).2.2,
      complexCpow_eq_exp_log_neg_phase_upper hz.2, Complex.cpow_def_of_ne_zero (by
          intro h
          have hre := congrArg Complex.re h
          simp only [Complex.sub_re, Complex.one_re] at hre
          have hre' : 1 - z.re = 0 := hre
          have hzre := (gaussNegativeCrossingDisk_real_bounds hz.1).2
          linarith) (c - a - b - 1),
      gaussNegativeCrossingWronskianModel]
    ring
  have hbase : (-1 / 2) + (1 / 8 : ℝ) * Complex.I ∈
      gaussNegativeCrossingUpper := by
    constructor
    · norm_num [gaussNegativeCrossingDisk, Metric.mem_ball, dist_eq_norm]
    · norm_num
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hF.mul hG.deriv).sub (hF.deriv.mul hG)) (((analyticOnNhd_const.mul (hlogNeg.mul analyticOnNhd_const).cexp).mul analyticOnNhd_const).mul (hlogOneSub.mul analyticOnNhd_const).cexp) (convex_ball _ _).isPreconnected hbase.1 (by
    filter_upwards [gaussNegativeCrossingUpper_isOpen.mem_nhds hbase] with z hz
    exact hUpper z hz)

/-- Under `c ∉ ℤ`, the crossing-disk Wronskian is nowhere zero. -/
theorem gaussNegativeCrossing_wronskian_ne_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    ∀ z ∈ gaussNegativeCrossingDisk,
      gaussCramerWronskian (gaussFMinus H a b c)
        (gaussNegativeCrossingSecond H a b c) z ≠ 0 := by
  intro z hz
  rw [gaussNegativeCrossing_wronskian_identity hH a b c hc z hz]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by
    intro h
    apply hc 1
    exact_mod_cast (sub_eq_zero.mp h).symm) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

end DOZZ.Proofs
