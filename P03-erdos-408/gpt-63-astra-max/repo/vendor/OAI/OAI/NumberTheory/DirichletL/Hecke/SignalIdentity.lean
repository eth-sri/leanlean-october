module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalGrowth

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeSignal
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology FourierTransform
open HeckeFamily Continuation

section
variable (χ : Character) (H : ℂ → ℂ)

def quotient (s : ℂ) : ℂ :=
  H s * HeckeReciprocal.reciprocal χ s

def amplitude (s : ℂ) : ℂ :=
  Complex.exp ((s - 5/6)^2) * quotient χ H s

def signal (c : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ)^(c : ℂ) * mellinInv (-2) (fun s => amplitude χ H <| -s) x

theorem quotient_differentiableAt
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re}) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (quotient χ H) s :=
  hH.differentiableAt (Complex.isOpen_re_gt (7/8) |>.mem_nhds (by linarith : (7/8 : ℝ) < s.re)) |>.mul
    <| HeckeReciprocal.reciprocal_differentiableAt χ
      <| lt_of_le_of_lt HeckeZeroSupremum.beta_le_one hs

theorem quotient_bound (hH : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖quotient χ H s‖ ≤ 3/2 * HeckeReciprocalBound.bound 2 := by
  have hn : ‖H s‖ ≤ 3/2 := by
    have h := norm_add_le (H s - 1) (1 : ℂ)
    have h' := hH s <| by linarith
    simp only [sub_add_cancel, norm_one] at h
    linarith
  unfold quotient
  rw [norm_mul]
  exact mul_le_mul hn (HeckeReciprocalBound.reciprocal_norm_le χ (by norm_num) hs)
    (norm_nonneg _) <| by norm_num

variable (c : ℝ) {x : ℝ} (hx : 0 < x)
include hx

theorem normalizedSignal_eq :
    normalizedSignal (signal χ H c) c x =
      mellinInv (-2) (fun s => amplitude χ H <| -s) x := by
  unfold normalizedSignal signal
  simp only [smul_eq_mul, ← mul_assoc]
  rw [Complex.cpow_neg, inv_mul_cancel₀]
  · simp
  · exact Complex.cpow_eq_zero_iff _ _ |>.not.mpr <| by simp [hx.ne']

theorem signal_eq_contour :
    signal χ H c x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x ((2 : ℂ) + y * I) := by
  unfold signal mellinInv
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold gaussianContourIntegrand amplitude
  rw [show -(((-2 : ℝ) : ℂ) + (-y : ℝ) * I) = (2 : ℂ) + y * I by push_cast; ring, ← mul_assoc, ← Complex.cpow_add]
  · ring_nf
  · exact Complex.ofReal_ne_zero.mpr hx.ne'

end

def quotientBound : ℝ := 3/2 * HeckeReciprocalBound.bound 2

theorem quotientBound_nonneg : 0 ≤ quotientBound := by
  unfold quotientBound HeckeReciprocalBound.bound
  positivity

section
variable (χ : Character) (H : ℂ → ℂ)

theorem amplitude_continuous_line
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re}) (a : ℝ) (ha : 1 < a) :
    Continuous fun y : ℝ => amplitude χ H <| (a : ℂ) + y * I := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hd : DifferentiableAt ℂ (amplitude χ H) <| (a : ℂ) + y * I := by
    unfold amplitude
    exact (differentiable_id.sub_const (5/6 : ℂ) |>.pow 2 |>.cexp.differentiableAt).mul
      <| quotient_differentiableAt χ H hH <| by simpa using ha
  have hm : Continuous fun v : ℝ => (a : ℂ) + v * I := by fun_prop
  exact hd.continuousAt.comp (f := fun v : ℝ => (a : ℂ) + v * I) hm.continuousAt

theorem amplitude_norm_bound (hH : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
    (a y : ℝ) (ha : 2 ≤ a) :
    ‖amplitude χ H <| (a : ℂ) + y * I‖ ≤
      Real.exp ((a-5/6)^2) * quotientBound * Real.exp (-(y^2)) := by
  have hn := norm_gaussianContourIntegrand (quotient χ H) 0 a y (Z := 1) zero_lt_one
  simp only [gaussianContourIntegrand, Complex.ofReal_one, Complex.ofReal_zero,
    add_zero, Complex.one_cpow, one_mul, Real.one_rpow] at hn
  change ‖amplitude χ H <| (a : ℂ) + y * I‖ = _ at hn
  rw [hn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (quotient_bound χ H hH <| by simpa using ha)
      (Real.exp_pos _).le) (Real.exp_pos _).le

variable (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re})
  (hb : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
include hH hb

theorem amplitude_integrable_line
    (a : ℝ) (ha : 2 ≤ a) : Integrable fun y : ℝ => amplitude χ H <| (a : ℂ) + y * I :=
  integrable_of_gaussian_bound _ _
    (amplitude_continuous_line χ H hH a <| by linarith).aestronglyMeasurable
    (amplitude_norm_bound χ H hb a · ha)

theorem contour_shift
    (c B : ℝ) (hB : 2 ≤ B) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    signal χ H c x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x ((B : ℂ) + y * I) := by
  rw [signal_eq_contour χ H c hx]
  congr 1
  apply vertical_integral_eq_of_gaussian_bound (C :=
    x^(2+c) * Real.exp ((B-5/6)^2) * quotientBound) _ hB
  · apply gaussianContourIntegrand_differentiableOn _ c hx
    intro z hz
    exact quotient_differentiableAt χ H hH (by linarith [hz.1]) |>.differentiableWithinAt
  · intro a ha y
    rw [norm_gaussianContourIntegrand _ _ _ _ hx]
    have hxpow : x^(a+c) ≤ x^(2+c) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 <| by linarith [ha.1]
    have hexp : Real.exp ((a-5/6)^2) ≤ Real.exp ((B-5/6)^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [ha.1, ha.2]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul _ (quotient_bound χ H hb <| by simpa using ha.1) (norm_nonneg _)
      <| mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    gcongr

end

def endpointConstant (B : ℝ) : ℝ :=
  ‖(1 / (2 * Real.pi) : ℂ)‖ * Real.exp ((B-5/6)^2) * quotientBound *
    ∫ y : ℝ, Real.exp (-(y^2))

theorem endpointConstant_nonneg (B : ℝ) : 0 ≤ endpointConstant B := by
  unfold endpointConstant
  have hq := quotientBound_nonneg
  positivity

section
variable (χ : Character) (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re})
include hH

section
variable (hb : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
include hb

theorem signal_bound_at_zero
    (c B : ℝ) (hB : 2 ≤ B) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖signal χ H c x‖ ≤ endpointConstant B * x^(B+c) := by
  rw [contour_shift χ H hH hb c B hB hx hx1, norm_mul]
  have hg : Integrable fun y : ℝ => Real.exp <| -(y^2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) <| by norm_num
  have hint := norm_integral_le_of_norm_le
    (hg.const_mul <| x^(B+c) * Real.exp ((B-5/6)^2) * quotientBound)
    (f := fun y : ℝ => gaussianContourIntegrand (quotient χ H) c x <| (B : ℂ) + y * I)
    <| ae_of_all _ fun y => by
      rw [norm_gaussianContourIntegrand _ _ _ _ hx]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (quotient_bound χ H hb <| by simpa using hB)
        <| mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left hint <| norm_nonneg (1/(2*Real.pi) : ℂ)
  rw [integral_const_mul] at h
  convert h using 1 ; unfold endpointConstant ; ring

theorem signal_rapidDecayAtZero (c : ℝ) : RapidDecayAtZero <| signal χ H c := by
  intro R
  let B := max 2 <| R-c
  apply IsBigO.of_bound <| endpointConstant B
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds <| show (0 : ℝ) < 1 by norm_num)] with x hx hx1
  have hpow : x^(B+c) ≤ x^R :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 <| by linarith [le_max_right (2 : ℝ) (R-c)]
  simpa only [Real.norm_eq_abs, abs_of_nonneg <| Real.rpow_nonneg hx.le R] using (signal_bound_at_zero χ H hH hb c B (le_max_left _ _) hx hx1 |>.trans
    <| mul_le_mul_of_nonneg_left hpow <| endpointConstant_nonneg B)

theorem amplitude_integrable_reflected :
    Integrable fun y : ℝ => amplitude χ H <| (2 : ℂ) - 2 * Real.pi * y * I := by
  convert (amplitude_integrable_line χ H hH hb 2 le_rfl |>.comp_mul_left'
    <| neg_ne_zero.mpr <| mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) using 1
  ext y
  congr 1
  push_cast
  ring

end

theorem amplitude_continuous_reflected :
    Continuous fun y : ℝ => amplitude χ H <| (2 : ℂ) - 2 * Real.pi * y * I := by
  have h := amplitude_continuous_line χ H hH 2 (by norm_num) |>.comp
    (show Continuous (-(2*Real.pi)*·) by fun_prop)
  convert h using 1
  ext y
  congr 1
  push_cast
  ring

variable (hb : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
include hb

theorem signal_continuousOn (c : ℝ) :
    ContinuousOn (signal χ H c) <| Ioi 0 := by
  let F : ℝ → ℂ := fun y => amplitude χ H <| -(((-2 : ℝ) : ℂ) + 2 * Real.pi * y * I)
  have harg (y : ℝ) : -(((-2 : ℝ) : ℂ) + 2 * Real.pi * y * I) =
      (2 : ℂ) - 2 * Real.pi * y * I := by push_cast; ring
  have hF : Integrable F := by
    simpa only [F, harg] using amplitude_integrable_reflected χ H hH hb
  have hinv : Continuous <| 𝓕⁻ F := by
    rw [funext <| Real.fourierInv_eq_fourier_neg F]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hF |>.comp continuous_neg
  have hpow (z : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ)^z) <| Ioi 0 :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun _ hx => Complex.ofReal_mem_slitPlane.mpr hx
  have hlog : ContinuousOn (-Real.log ·) <| Ioi 0 := fun x hx => Real.continuousAt_log hx.ne' |>.neg.continuousWithinAt
  apply hpow (c : ℂ) |>.mul (hpow (2 : ℂ) |>.mul <| hinv.comp_continuousOn hlog) |>.congr
  intro x hx
  unfold signal
  rw [mellinInv_eq_fourierInv _ _ hx]
  simp only [smul_eq_mul, Complex.ofReal_neg, neg_neg, Complex.ofReal_ofNat,
    F, Pi.mul_apply, Function.comp_apply]

theorem signal_locallyIntegrable (c : ℝ) :
    LocallyIntegrableOn (signal χ H c) <| Ioi 0 :=
  signal_continuousOn χ H hH hb c |>.locallyIntegrableOn measurableSet_Ioi

theorem signalMellin_eq_amplitude_on_line (c a : ℝ) (ha : a < 2)
    (htop : signal χ H c =O[atTop] (·^(a+c))) (y : ℝ) :
    signalMellin (signal χ H c) c ((2 : ℂ) - 2 * Real.pi * y * I) =
      amplitude χ H ((2 : ℂ) - 2 * Real.pi * y * I) := by
  apply signalMellin_eq_on_line _ _ c 2
    (signalMellin_convergent _ a c (signal_locallyIntegrable χ H hH hb c) htop
      (signal_rapidDecayAtZero χ H hH hb c) <| by simpa using ha)
    (amplitude_integrable_reflected χ H hH hb) <| amplitude_continuous_reflected χ H hH
  intro x hx
  exact normalizedSignal_eq χ H c hx

end
open scoped Classical

private theorem line_tendsto_punctured :
    Tendsto (fun y : ℝ => (2 : ℂ) - 2 * Real.pi * y * I) (𝓝[≠] 0) (𝓝[≠] (2 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous fun y : ℝ => (2 : ℂ) - 2 * Real.pi * y * I := by fun_prop
    simpa using h.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact hy <| by nlinarith [Real.pi_pos]

theorem signalMellin_eq_amplitude (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re})
    (hb : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
    (c a : ℝ) (ha : a < 2)
    (htop : signal χ H c =O[atTop] (fun x : ℝ => x^(a+c)))
    {s : ℂ} (hs : max a 1 < s.re) :
    signalMellin (signal χ H c) c s = amplitude χ H s := by
  have hF := signalMellin_analytic (signal χ H c) a c
    (signal_locallyIntegrable χ H hH hb c) htop <| signal_rapidDecayAtZero χ H hH hb c
  have hFa : AnalyticOnNhd ℂ (signalMellin (signal χ H c) c) {z : ℂ | max a 1 < z.re} :=
    hF.mono fun _ hz => le_max_left a 1 |>.trans_lt hz
  have hA : AnalyticOnNhd ℂ (amplitude χ H) {z : ℂ | max a 1 < z.re} := by
    apply Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt _) |>.2
    intro z hz
    have hq := quotient_differentiableAt χ H hH <| le_max_right a 1 |>.trans_lt hz
    exact (differentiable_id.sub_const (5/6 : ℂ) |>.pow 2 |>.cexp.differentiableAt).mul hq |>.differentiableWithinAt
  apply hFa.eqOn_of_preconnected_of_frequently_eq hA (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (2 : ℂ)) (by simpa using max_lt ha (by norm_num : (1 : ℝ) < 2)) _ hs
  apply line_tendsto_punctured.frequently
  exact Filter.Frequently.of_forall fun y => signalMellin_eq_amplitude_on_line χ H hH hb c a ha htop y

variable (χ : Character)

def targetRegularizer (s : ℂ) : ℂ :=
  if χ.residue = 1 then s-1 else 1

def regularL (s : ℂ) : ℂ :=
  if χ.residue = 1 then HeckeOrigin.poleRemoved χ s else LFunction χ s

theorem targetRegularizer_entire : Differentiable ℂ <| targetRegularizer χ := by
  by_cases h : χ.residue = 1
  · have he : targetRegularizer χ = fun z : ℂ => z-1 := by funext z; simp [targetRegularizer, h]
    rw [he]
    exact differentiable_id.sub_const 1
  · have he : targetRegularizer χ = fun _ : ℂ => (1 : ℂ) := by funext z; simp [targetRegularizer, h]
    rw [he]
    exact differentiable_const 1

theorem regularL_entire : Differentiable ℂ <| regularL χ := by
  by_cases h : χ.residue = 1
  · have he : regularL χ = HeckeOrigin.poleRemoved χ := by funext z; simp [regularL, h]
    rw [he]
    exact HeckeOrigin.poleRemoved_entire χ
  · have he : regularL χ = LFunction χ := by funext z; simp [regularL, h]
    rw [he]
    exact LFunction_entire_nonprincipal χ h

section
variable {s : ℂ} (h0 : s ≠ 0) (hpole : s ≠ 1 ∨ χ.residue ≠ 1)
include hpole

include h0 in
theorem regularL_eq :
    regularL χ s = targetRegularizer χ s * LFunction χ s := by
  by_cases h : χ.residue = 1
  · simp only [regularL, targetRegularizer, h, ite_true]
    exact HeckeOrigin.poleRemoved_eq χ h0 <| hpole.resolve_right <| not_not.mpr h
  · simp [regularL, targetRegularizer, h]

theorem targetRegularizer_ne_zero : targetRegularizer χ s ≠ 0 := by
  by_cases h : χ.residue = 1
  · simpa only [targetRegularizer, h, ite_true, sub_ne_zero] using
      hpole.resolve_right <| not_not.mpr h
  · simp [targetRegularizer, h]

end

theorem nonzero_of_probe_bounds (H : ℂ → ℂ) (J : ℝ → ℂ)
    (β ω σ c : ℝ) (hβ : β ≤ 1) (hω0 : 0 < ω) (hω : ω < β-7/8) (hσ : 0 < σ)
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 7/8 < s.re})
    (hb : ∀ s : ℂ, 7/8 < s.re → ‖H s - 1‖ ≤ 1/2)
    (hJ : J =O[atTop] (fun x : ℝ => x^(7/8+c+ω)))
    (herror : (fun x => J x - signal χ H c x) =O[atTop]
      (fun x : ℝ => x^(β+c-σ)))
    {ρ : ℂ} (hρ : β - Supremum.continuationMargin β ω σ < ρ.re)
    (hpole : ρ ≠ 1 ∨ χ.residue ≠ 1) : LFunction χ ρ ≠ 0 := by
  let a := β - Supremum.continuationMargin β ω σ
  have ha2 : a < 2 := by
    have hp := Supremum.continuationMargin_pos hω hσ
    dsimp [a]
    linarith
  have htop : signal χ H c =O[atTop] (fun x : ℝ => x^(a+c)) := by
    have h := common_signal_bound_with_margin J (signal χ H c) β ω σ c hJ herror
    convert h using 1; dsimp [a]; ring_nf
  have hHd := hH.differentiableOn
  apply nonzero_of_common_signal β ω σ c hω0 (LFunction χ) (regularL χ)
    (targetRegularizer χ) H J (signal χ H c)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (regularL_entire χ) |>.mono <| Set.subset_univ _)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (targetRegularizer_entire χ) |>.mono <| Set.subset_univ _)
    hH hb (signal_locallyIntegrable χ H hHd hb c) (signal_rapidDecayAtZero χ H hHd hb c)
    hJ herror _ hρ _ <| targetRegularizer_ne_zero χ hpole
  · intro s hs
    have hs1 : 1 < s.re := le_max_right a 1 |>.trans_lt hs
    have h0 : s ≠ 0 := by intro h; norm_num [h] at hs1
    have h1 : s ≠ 1 := by intro h; norm_num [h] at hs1
    rw [regularL_eq χ h0 <| Or.inl h1, signalMellin_eq_amplitude χ H hHd hb c a ha2 htop hs]
    unfold amplitude quotient gaussianMultiplier
    rw [HeckeReciprocal.reciprocal_eq_inv χ h0 h1]
    have hn := LFunction_ne_zero_of_one_lt_re χ hs1
    field_simp
  · apply regularL_eq χ _ hpole
    intro h
    have hbound := Supremum.continuation_boundary_gt (β := β) (σ := σ) hω0
    rw [h] at hρ
    norm_num at hρ
    linarith

end OAI.SevenEighths.HeckeSignal

namespace OAI.SevenEighths.HeckeSignalShift
open Complex
open scoped Topology
open HeckeFamily HeckeSignal Continuation

section
variable (χ : Character) (H : ℂ → ℂ)

theorem quotient_holomorphic
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re}) {a : ℝ}
    (ha : (7/8 : ℝ)<a) (hβ : HeckeZeroSupremum.beta < a) :
    DifferentiableOn ℂ (quotient χ H) {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} := fun s hs => hH.differentiableAt (Complex.isOpen_re_gt (7/8) |>.mem_nhds
    <| ha.trans_le hs.1) |>.mul
    (HeckeReciprocal.reciprocal_differentiableAt χ <| hβ.trans_le hs.1) |>.differentiableWithinAt

theorem quotient_polynomial_bound (hb : ∀ s : ℂ, 7/8<s.re → ‖H s-1‖ ≤ 1/2)
    {a C : ℝ} (n : ℕ) (ha : (7/8 : ℝ)<a) (_hC : 0 ≤ C)
    (hR : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^n))
    {s : ℂ} (hs : a ≤ s.re ∧ s.re ≤ 2) :
    ‖quotient χ H s‖ ≤ 3/2*C*(1+|s.im|^n) := by
  have hnorm : ‖H s‖ ≤ 3/2 := by
    have ht := norm_add_le (H s-1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at ht
    linarith [hb s (ha.trans_le hs.1)]
  unfold quotient
  rw [norm_mul]
  exact le_of_le_of_eq (mul_le_mul hnorm (hR s hs.1 hs.2) (norm_nonneg _) <| by norm_num) <| by ring

theorem contour_shift_left (hH : DifferentiableOn ℂ H {s : ℂ | 7/8<s.re})
    (hb : ∀ s : ℂ, 7/8<s.re → ‖H s-1‖ ≤ 1/2)
    (c a C : ℝ) (n : ℕ) (ha : (7/8 : ℝ)<a) (ha2 : a ≤ 2)
    (hβ : HeckeZeroSupremum.beta < a) (hC : 0 ≤ C)
    (hR : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^n))
    {x : ℝ} (hx : 1 ≤ x) :
    signal χ H c x = (1/(2*Real.pi) : ℂ)*
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x ((a : ℂ)+y*I) := by
  have hx0 : 0 < x := by linarith
  rw [signal_eq_contour χ H c hx0]
  congr 1
  apply Eq.symm
  apply vertical_integral_eq_of_polynomial_gaussian_bound _ n ha2
    (gaussianContourIntegrand_differentiableOn (quotient_holomorphic χ H hH ha hβ) c hx0)
    (C := x^(2+c)*Real.exp ((2-5/6 : ℝ)^2)*(3/2*C))
  intro b hb' y
  rw [norm_gaussianContourIntegrand _ _ _ _ hx0]
  have hxpow : x^(b+c) ≤ x^(2+c) :=
    Real.rpow_le_rpow_of_exponent_le hx <| by linarith [hb'.2]
  have he : Real.exp ((b-5/6)^2) ≤ Real.exp ((2-5/6 : ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hb'.1,hb'.2]
  have hq := quotient_polynomial_bound χ H hb n ha hC hR
    (s := (b : ℂ)+y*I) <| by simpa using hb'
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hq
  calc
    _ ≤ x^(2+c)*Real.exp ((2-5/6 : ℝ)^2) *
        (3/2*C*(1+|y|^n))*Real.exp (-(y^2)) := by gcongr
    _ = _ := by unfold polynomialGaussian; ring

end

def infinityConstant (a C : ℝ) (n : ℕ) : ℝ :=
  ‖(1/(2*Real.pi) : ℂ)‖*Real.exp ((a-5/6)^2)*(3/2*C)*
    ∫ y : ℝ, polynomialGaussian n y

end OAI.SevenEighths.HeckeSignalShift

namespace OAI.SevenEighths.HeckeSignalBounds
open scoped Topology
open HeckeFamily HeckeSignal Continuation

theorem contour_shift_left (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8<s.re})
    (hb : ∀ s : ℂ, 7/8<s.re → ‖H s-1‖ ≤ 1/2)
    (c a : ℝ) (ha : (7/8 : ℝ)<a) (ha2 : a ≤ 2)
    (hβ : HeckeZeroSupremum.beta<a) {x : ℝ} (hx : 1≤x) :
    signal χ H c x = (1/(2*Real.pi) : ℂ)*
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x ((a : ℂ)+y*Complex.I) := by
  obtain ⟨C,hC,hbound⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound χ a hβ
  exact HeckeSignalShift.contour_shift_left χ H hH hb c a C 2 ha ha2 hβ hC
    (fun s hs _ => hbound s hs) hx

end OAI.SevenEighths.HeckeSignalBounds
