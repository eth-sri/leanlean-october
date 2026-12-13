module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

namespace OAI.SevenEighths.Supremum

def continuationMargin (β ω σ : ℝ) : ℝ := min (β - 7 / 8 - ω) σ

theorem continuationMargin_pos {β ω σ : ℝ}
    (hω : ω < β - 7 / 8) (hσ : 0 < σ) :
    0 < continuationMargin β ω σ := lt_min (sub_pos.mpr hω) hσ

theorem continuationMargin_le_gap (β ω σ : ℝ) :
    continuationMargin β ω σ ≤ β - 7 / 8 - ω :=
  min_le_left _ _

theorem continuation_boundary_gt {β ω σ : ℝ} (hω : 0 < ω) :
    7 / 8 < β - continuationMargin β ω σ := by
  have h := continuationMargin_le_gap β ω σ
  linarith

theorem max_signal_exponents (β ω σ c : ℝ) :
    max (7 / 8 + c + ω) (β + c - σ) =
      β + c - continuationMargin β ω σ := by
  unfold continuationMargin
  rcases le_total (β - 7 / 8 - ω) σ with h | h
  · grind
  · rw [min_eq_right h, max_eq_right <| by linarith]

theorem exists_gt_supremum_sub {S : Set ℝ} (hne : S.Nonempty)
    (hbounded : BddAbove S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, sSup S - ε < x := by
  apply lt_csSup_iff hbounded hne |>.mp
  linarith

theorem exists_gt_supremum_sub_of_insert {S : Set ℝ} {a ε : ℝ}
    (hbounded : BddAbove <| insert a S) (hε : 0 < ε)
    (ha : a ≤ sSup (insert a S) - ε) :
    ∃ x ∈ S, sSup (insert a S) - ε < x := by
  obtain ⟨x, hx, hlt⟩ :=
    exists_gt_supremum_sub (Set.insert_nonempty a S) hbounded hε
  rcases Set.mem_insert_iff.mp hx with hxa | hxS
  · grind
  · exact ⟨x, hxS, hlt⟩

end OAI.SevenEighths.Supremum

namespace OAI.SevenEighths.Continuation
open Filter MeasureTheory
open scoped Topology

section
variable (f : ℝ → ℂ)

def signalMellin (c : ℝ) (s : ℂ) : ℂ :=
  mellin f <| -(s + (c : ℂ))

def RapidDecayAtZero : Prop :=
  ∀ B : ℝ, f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ B)

end

theorem rpow_isBigO_atTop_of_le {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] (· ^ b) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg <| Real.rpow_nonneg (by linarith : 0 ≤ x) _] using
    Real.rpow_le_rpow_of_exponent_le hx h

section
variable (J f : ℝ → ℂ)

theorem common_signal_bound (a b : ℝ)
    (hJ : J =O[atTop] (· ^ a))
    (herror : (fun x => J x - f x) =O[atTop] (· ^ b)) :
    f =O[atTop] (· ^ max a b) := by
  have h₁ := hJ.trans <| rpow_isBigO_atTop_of_le <| le_max_left a b
  have h₂ := herror.trans <| rpow_isBigO_atTop_of_le <| le_max_right a b
  simpa using h₁.sub h₂

theorem common_signal_bound_with_margin (β ω σ c : ℝ)
    (hJ : J =O[atTop] (· ^ (7 / 8 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (· ^ (β + c - σ))) :
    f =O[atTop] (· ^ (β + c - Supremum.continuationMargin β ω σ)) := by
  simpa only [Supremum.max_signal_exponents] using
    common_signal_bound J f (7 / 8 + c + ω) (β + c - σ) hJ herror

end

section
variable (f : ℝ → ℂ) (a c : ℝ) (hlocal : LocallyIntegrableOn f <| Set.Ioi 0)
  (htop : f =O[atTop] (· ^ (a + c))) (hzero : RapidDecayAtZero f)
include hlocal htop hzero

theorem signalMellin_convergent {s : ℂ} (hs : a < s.re) :
    MellinConvergent f <| -(s + (c : ℂ)) := by
  apply mellinConvergent_of_isBigO_rpow (a := -(a+c))
    (b := (-(s + (c : ℂ))).re - 1) hlocal
  · simpa using htop
  · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  · exact hzero _
  · linarith

theorem signalMellin_analytic :
    AnalyticOnNhd ℂ (signalMellin f c) {s : ℂ | a < s.re} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt a)).2
  intro s hs
  have hd : DifferentiableAt ℂ (mellin f) <| -(s + (c : ℂ)) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := -(a+c))
      (b := (-(s + (c : ℂ))).re - 1) hlocal
    · simpa using htop
    · simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
      change a < s.re at hs
      linarith
    · exact hzero _
    · linarith
  exact (hd.comp s ((differentiableAt_id.add_const (c : ℂ)).neg)).differentiableWithinAt

end

theorem product_identity_on_halfPlane (a b : ℝ) (L M W : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | a < s.re})
    (hM : AnalyticOnNhd ℂ M {s : ℂ | a < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | a < s.re})
    (heq : ∀ s : ℂ, max a b < s.re → L s * M s = W s) :
    Set.EqOn (fun s => L s * M s) W {s : ℂ | a < s.re} := by
  let z : ℂ := (max a b + 1 : ℝ)
  have hz : a < z.re := by dsimp [z]; linarith [le_max_left a b]
  have hz' : max a b < z.re := by dsimp [z]; simp
  exact hL.mul hM |>.eqOn_of_preconnected_of_eventuallyEq hW
    (convex_halfSpace_re_gt a).isPreconnected hz <| by
      filter_upwards [(Complex.isOpen_re_gt <| max a b).mem_nhds hz'] with s hs
      exact heq s hs

theorem nonzero_of_regularized_signal (a b c : ℝ)
    (L Lregular R W : ℂ → ℂ) (f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular {s : ℂ | a < s.re})
    (hR : AnalyticOnNhd ℂ R {s : ℂ | a < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | a < s.re})
    (hlocal : LocallyIntegrableOn f <| Set.Ioi 0)
    (htop : f =O[atTop] (· ^ (a + c)))
    (hzero : RapidDecayAtZero f)
    (heq : ∀ s : ℂ, max a b < s.re →
      Lregular s * signalMellin f c s = R s * W s)
    {ρ : ℂ} (hρ : a < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ)
    (hRρ : R ρ ≠ 0) (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by
  have hid := product_identity_on_halfPlane a b Lregular (signalMellin f c)
    (fun s => R s * W s) hL (signalMellin_analytic f a c hlocal htop hzero)
    (hR.mul hW) heq hρ
  intro hz
  grind

theorem multiplier_ne_zero {H : ℂ → ℂ} {s : ℂ}
    (h : ‖H s - 1‖ ≤ (1 / 2 : ℝ)) : H s ≠ 0 := by
  intro hz
  simp [hz] at h
  norm_num at h

def gaussianMultiplier (H : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.exp ((s - 5 / 6) ^ 2) * H s

section
variable {H : ℂ → ℂ}

theorem gaussianMultiplier_analytic {U : Set ℂ}
    (hH : AnalyticOnNhd ℂ H U) : AnalyticOnNhd ℂ (gaussianMultiplier H) U := analyticOnNhd_id.sub analyticOnNhd_const |>.pow 2 |>.cexp.mul hH

theorem gaussianMultiplier_ne_zero {s : ℂ}
    (hH : ‖H s - 1‖ ≤ (1 / 2 : ℝ)) : gaussianMultiplier H s ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) <| multiplier_ne_zero hH

end

theorem nonzero_of_common_signal (β ω σ c : ℝ) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R
      {s : ℂ | β - Supremum.continuationMargin β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 7 / 8 < s.re})
    (hcontract : ∀ s : ℂ, 7 / 8 < s.re → ‖H s - 1‖ ≤ (1 / 2 : ℝ))
    (hlocal : LocallyIntegrableOn f <| Set.Ioi 0)
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] (· ^ (7 / 8 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (· ^ (β + c - σ)))
    (heq : ∀ s : ℂ, max (β - Supremum.continuationMargin β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - Supremum.continuationMargin β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 := by
  have hboundary := Supremum.continuation_boundary_gt (β := β) (σ := σ) hω
  have hH' :=
    hH.mono fun s hs => lt_trans hboundary hs
  exact nonzero_of_regularized_signal _ 1 c L Lregular R (gaussianMultiplier H) f
    hL hR (gaussianMultiplier_analytic hH') hlocal (by
      have hexp : β - Supremum.continuationMargin β ω σ + c =
          β + c - Supremum.continuationMargin β ω σ := by ring
      simpa only [hexp] using common_signal_bound_with_margin J f β ω σ c hJ herror) hzero heq hρ hregular
    hRρ <| gaussianMultiplier_ne_zero <| hcontract ρ <| lt_trans hboundary hρ

open Set
open scoped FourierTransform

theorem integrable_logProfile {f : ℝ → ℂ} {σ : ℝ}
    (hf : MellinConvergent f (σ : ℂ)) :
    Integrable fun u : ℝ => Real.exp (-σ * u) • f (Real.exp <| -u) := by
  have hder : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ => mul_neg_one (Real.exp <| -x) ▸
      (Real.hasDerivAt_exp (-x) |>.comp x <| hasDerivAt_neg x).hasDerivWithinAt
  have himage : Real.exp ∘ Neg.neg '' (univ : Set ℝ) = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective,
      Set.image_univ, Real.range_exp]
  rw [MellinConvergent, ← himage,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hder <| Real.exp_injective.injOn.comp neg_injective.injOn <| univ.mapsTo_univ _] at hf
  have heq (u : ℝ) :
      |-(Real.exp <| -u)| • ((Real.exp <| -u : ℂ) ^ ((σ : ℂ) - 1) • f (Real.exp <| -u)) =
        Real.exp (-σ * u) • f (Real.exp <| -u) := by
    rw [abs_neg, abs_of_pos <| Real.exp_pos _]
    change (Real.exp <| -u : ℂ) *
      ((Real.exp <| -u : ℂ) ^ ((σ : ℂ) - 1) * f (Real.exp <| -u)) =
        (Real.exp <| -σ * u : ℂ) * f (Real.exp <| -u)
    rw [← mul_assoc]
    congr 1
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (Real.exp_pos <| -u).le]
    norm_cast
    rw [Real.rpow_def_of_pos <| Real.exp_pos <| -u, Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  simpa only [Function.comp_apply, integrableOn_univ, heq] using hf

theorem mellin_mellinInv_eq (σ : ℝ) (F : ℂ → ℂ) (f : ℝ → ℂ)
    (hf : MellinConvergent f (σ : ℂ))
    (hF : Integrable fun y : ℝ => F <| (σ : ℂ) + 2 * Real.pi * y * Complex.I)
    (hcont : Continuous fun y : ℝ => F <| (σ : ℂ) + 2 * Real.pi * y * Complex.I)
    (hrep : ∀ x : ℝ, 0 < x → f x = mellinInv σ F x) (y : ℝ) :
    mellin f ((σ : ℂ) + 2 * Real.pi * y * Complex.I) =
      F ((σ : ℂ) + 2 * Real.pi * y * Complex.I) := by
  let A : ℝ → ℂ := fun y => F <| (σ : ℂ) + 2 * Real.pi * y * Complex.I
  let g := fun u => Real.exp (-σ * u) • f (Real.exp <| -u)
  have hg : Integrable g := integrable_logProfile hf
  have hginv : g = 𝓕⁻ A := by
    funext u
    dsimp [g]
    rw [hrep _ <| Real.exp_pos _, mellinInv_eq_fourierInv _ _ <| Real.exp_pos _]
    simp only [Real.log_exp, neg_neg]
    change (Real.exp <| -σ * u : ℂ) *
      ((Real.exp <| -u : ℂ) ^ (-(σ : ℂ)) * 𝓕⁻ A u) = 𝓕⁻ A u
    rw [← mul_assoc, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Real.exp_pos <| -u).le]
    have hc : Real.exp (-σ * u) * Real.exp (-u) ^ (-σ) = 1 := by
      rw [Real.rpow_def_of_pos <| Real.exp_pos <| -u, Real.log_exp, ← Real.exp_add]
      rw [show -σ * u + -u * -σ = 0 by ring, Real.exp_zero]
    rw [← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]
  have hfourier : Integrable <| 𝓕 A := by
    have hn := hg.comp_neg
    rw [hginv] at hn
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hn
  rw [mellin_eq_fourier]
  have hre : ((σ : ℂ) + 2 * Real.pi * y * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + 2 * Real.pi * y * Complex.I).im / (2 * Real.pi) = y := by
    simp
  rw [hre, him]
  change 𝓕 g y = A y
  rw [hginv]
  exact hF.fourier_fourierInv_eq hfourier hcont.continuousAt

section
variable (f : ℝ → ℂ)

def normalizedSignal (c : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-(c : ℂ)) • f x

theorem mellin_normalizedSignal (c : ℝ) (s : ℂ) :
    mellin (normalizedSignal f c) (-s) = signalMellin f c s := by
  unfold normalizedSignal signalMellin
  rw [mellin_cpow_smul]
  congr 1
  ring

theorem signalMellin_eq_on_line (A : ℂ → ℂ) (c d : ℝ)
    (hf : MellinConvergent f <| -((d : ℂ) + (c : ℂ)))
    (hA : Integrable fun y : ℝ => A <| (d : ℂ) - 2 * Real.pi * y * Complex.I)
    (hcont : Continuous fun y : ℝ => A <| (d : ℂ) - 2 * Real.pi * y * Complex.I)
    (hrep : ∀ x : ℝ, 0 < x → normalizedSignal f c x =
      mellinInv (-d) (fun s => A <| -s) x) (y : ℝ) :
    signalMellin f c ((d : ℂ) - 2 * Real.pi * y * Complex.I) =
      A ((d : ℂ) - 2 * Real.pi * y * Complex.I) := by
  have hf' : MellinConvergent (normalizedSignal f c) ((-d : ℝ) : ℂ) := by
    unfold normalizedSignal
    apply MellinConvergent.cpow_smul.mpr
    convert hf using 1; push_cast; ring
  have harg (y : ℝ) : -(((-d : ℝ) : ℂ) + 2 * Real.pi * y * Complex.I) =
      (d : ℂ) - 2 * Real.pi * y * Complex.I := by push_cast; ring
  have hA' : Integrable
      fun y : ℝ => A <| -(((-d : ℝ) : ℂ) + 2 * Real.pi * y * Complex.I) := by
    simpa only [harg] using hA
  have hid := mellin_mellinInv_eq (-d) (fun s => A <| -s)
    (normalizedSignal f c) hf' hA' (by
      simpa only [harg] using hcont) hrep y
  rw [harg] at hid
  rw [← mellin_normalizedSignal]
  convert hid using 1; congr 1; push_cast; ring

end
open Complex

section
variable (F : ℂ → ℂ)

theorem vertical_integral_eq_of_horizontal_vanish {a b : ℝ}
    (hab : a ≤ b) (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (ha : Integrable fun y : ℝ => F <| (a : ℂ) + y * I)
    (hb : Integrable fun y : ℝ => F <| (b : ℂ) + y * I)
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + (-T) * I))
      atTop <| 𝓝 0)
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + T * I))
      atTop <| 𝓝 0) :
    (∫ y : ℝ, F ((a : ℂ) + y * I)) = ∫ y : ℝ, F ((b : ℂ) + y * I) := by
  have hrect (T : ℝ) :
      (∫ x : ℝ in a..b, F ((x : ℂ) + (-T) * I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + T * I)) +
      I * (∫ y : ℝ in -T..T, F ((b : ℂ) + y * I)) -
      I * (∫ y : ℝ in -T..T, F ((a : ℂ) + y * I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F
      ((a : ℂ) + (-T) * I) ((b : ℂ) + T * I) <| hhol.mono ?_
    · simpa [smul_eq_mul] using h
    · intro z hz
      have hzre := hz.1
      simpa [uIcc_of_le hab] using hzre
  have hzero :=
    tendsto_nhds_unique (hbot.sub htop |>.add
      (intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id |>.const_mul I) |>.sub
      <| intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id |>.const_mul I) <| by simpa only [id_eq, hrect] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  exact mul_left_cancel₀ I_ne_zero (by simpa using sub_eq_zero.mp hzero) |>.symm

theorem horizontal_integral_tendsto_zero (a b C : ℝ)
    (hbound : ∀ x ∈ Set.uIcc a b, ∀ y : ℝ,
      ‖F <| (x : ℂ) + y * I‖ ≤ C * Real.exp (-(y ^ 2))) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + T * I)) atTop <| 𝓝 0 := by
  have hnorm (T : ℝ) :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      fun x hx => hbound x (uIoc_subset_uIcc hx) T
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hnorm
    <| by simpa using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp <| tendsto_pow_atTop <| by decide) |>.const_mul C |>.mul_const |b-a|

end

theorem integrable_of_gaussian_bound (f : ℝ → ℂ) (C : ℝ)
    (hmeas : AEStronglyMeasurable f) (hbound : ∀ y, ‖f y‖ ≤ C * Real.exp (-(y ^ 2))) :
    Integrable f := by
  have hg : Integrable fun y : ℝ => C * Real.exp (-(y ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num) |>.const_mul C
  exact hg.mono' hmeas <| ae_of_all _ hbound

theorem vertical_integral_eq_of_gaussian_bound (F : ℂ → ℂ) {a b C : ℝ}
    (hab : a ≤ b) (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖F <| (x : ℂ) + y * I‖ ≤ C * Real.exp (-(y ^ 2))) :
    (∫ y : ℝ, F ((a : ℂ) + y * I)) = ∫ y : ℝ, F ((b : ℂ) + y * I) := by
  have hc (x : ℝ) (hx : x ∈ Icc a b) : Continuous fun y : ℝ => F <| (x : ℂ) + y * I :=
    hhol.continuousOn.comp_continuous (by fun_prop) <| by simpa using hx
  apply vertical_integral_eq_of_horizontal_vanish F hab hhol
    (integrable_of_gaussian_bound _ C (hc a ⟨le_rfl, hab⟩).aestronglyMeasurable
      <| hbound a ⟨le_rfl, hab⟩)
    <| integrable_of_gaussian_bound _ C (hc b ⟨hab, le_rfl⟩).aestronglyMeasurable
      <| hbound b ⟨hab, le_rfl⟩
  · have h := horizontal_integral_tendsto_zero (fun s => F <| (s.re : ℂ) - s.im * I) a b C ?_
    · simpa [sub_eq_add_neg, neg_mul] using h
    · intro x hx y
      simpa [sub_eq_add_neg, neg_mul] using hbound x (by simpa [uIcc_of_le hab] using hx) <| -y
  · exact horizontal_integral_tendsto_zero F a b C
      <| by simpa [uIcc_of_le hab] using hbound

section
variable (G : ℂ → ℂ)

def gaussianContourIntegrand (c Z : ℝ) (s : ℂ) : ℂ :=
  (Z : ℂ) ^ (s + (c : ℂ)) * Complex.exp ((s - 5 / 6) ^ 2) * G s

theorem norm_gaussianContourIntegrand (c x y : ℝ) {Z : ℝ}
    (hZ : 0 < Z) :
    ‖gaussianContourIntegrand G c Z <| (x : ℂ) + y * I‖ =
      Z ^ (x + c) * Real.exp ((x - 5 / 6) ^ 2) *
        ‖G <| (x : ℂ) + y * I‖ * Real.exp (-(y ^ 2)) := by
  unfold gaussianContourIntegrand
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_exp]
  have hre : (((x : ℂ) + y * I - 5 / 6) ^ 2).re = (x - 5 / 6) ^ 2 - y ^ 2 := by
    simp [pow_two]
  rw [hre, Real.exp_sub]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, zero_mul, sub_self,
    add_zero, Real.exp_neg]
  ring

end

theorem gaussianContourIntegrand_differentiableOn {G : ℂ → ℂ} {U : Set ℂ}
    (hG : DifferentiableOn ℂ G U) (c : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    DifferentiableOn ℂ (gaussianContourIntegrand G c Z) U := by
  apply DifferentiableOn.mul _ hG
  apply DifferentiableOn.mul
  · exact differentiable_id.add_const (c : ℂ) |>.const_cpow
      (Or.inl <| Complex.ofReal_ne_zero.mpr hZ.ne') |>.differentiableOn
  fun_prop

section
variable (n : ℕ)

section
variable (y : ℝ)

def polynomialGaussian : ℝ :=
  (1+|y|^n)*Real.exp (-(y^2))

theorem polynomialGaussian_nonneg : 0 ≤ polynomialGaussian n y := by
  unfold polynomialGaussian
  positivity

theorem polynomialGaussian_even :
    polynomialGaussian n (-y) = polynomialGaussian n y := by
  simp [polynomialGaussian]

end

theorem polynomialGaussian_integrable : Integrable <| polynomialGaussian n := by
  have hp := integrable_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0 : ℝ)<1) (show (-1 : ℝ)<(n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]) |>.norm
  have hg := integrable_exp_neg_mul_sq (b := 1) <| by norm_num
  have he : (fun y : ℝ => ‖y^(n : ℝ)*Real.exp (-1*y^2)‖) =
      fun y : ℝ => |y|^n*Real.exp (-(y^2)) := by
    funext y
    simp [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_of_pos <| Real.exp_pos _]
  rw [he] at hp
  convert hg.add hp using 1
  funext y
  simp [polynomialGaussian, add_mul]

theorem polynomialGaussian_tendsto :
    Tendsto (polynomialGaussian n) atTop <| 𝓝 0 := by
  have hp := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (by norm_num : (0 : ℝ)<1) (n : ℝ)
  rw [cocompact_eq_atBot_atTop] at hp
  have hp' := hp.mono_left le_sup_right
  change Tendsto (fun y => (1+|y|^n)*Real.exp (-(y^2))) atTop <| 𝓝 0
  simpa [Real.rpow_natCast, add_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp <| tendsto_pow_atTop <| by decide) |>.add hp'

end

section
variable (F : ℂ → ℂ) {a b C : ℝ}

section
variable (E : ℝ → ℝ) (hE : Integrable E) (heven : ∀ y, E (-y)=E y) (hlim : Tendsto E atTop <| 𝓝 0)
  (n : ℕ) (hab : a ≤ b) (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
include hab hhol

include hE heven hlim in
theorem vertical_integral_eq_of_even_envelope
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, ‖F <| (x : ℂ)+y*I‖ ≤ C*E y) :
    (∫ y : ℝ, F ((a : ℂ)+y*I)) = ∫ y : ℝ, F ((b : ℂ)+y*I) := by
  have hc (x : ℝ) (hx : x ∈ Icc a b) : Continuous fun y : ℝ => F <| (x : ℂ)+y*I :=
    hhol.continuousOn.comp_continuous (by fun_prop) <| by intro y; simpa using hx
  have hint (x : ℝ) (hx : x ∈ Icc a b) :=
    hE.const_mul C |>.mono' (hc x hx).aestronglyMeasurable <| ae_of_all _ <| hbound x hx
  have hhorizontal (sgn : ℝ) (heq : ∀ y, E (sgn*y)=E y) :
      Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ)+sgn*T*I)) atTop <| 𝓝 0 := by
    have hnorm (T : ℝ) : ‖∫ x : ℝ in a..b, F ((x : ℂ)+sgn*T*I)‖ ≤ C*E T*|b-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      simpa only [heq, Complex.ofReal_mul] using hbound x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx) <| sgn*T
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm
      <| by simpa using hlim.const_mul C |>.mul_const |b-a|
  apply vertical_integral_eq_of_horizontal_vanish F hab hhol
    (hint a ⟨le_rfl,hab⟩) <| hint b ⟨hab,le_rfl⟩
  · simpa using hhorizontal (-1) <| by simpa only [neg_one_mul] using heven
  · simpa using hhorizontal 1 <| by simp

theorem vertical_integral_eq_of_polynomial_gaussian_bound
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖F <| (x : ℂ)+y*I‖ ≤ C*polynomialGaussian n y) :
    (∫ y : ℝ, F ((a : ℂ)+y*I)) = ∫ y : ℝ, F ((b : ℂ)+y*I) :=
  vertical_integral_eq_of_even_envelope F _ (polynomialGaussian_integrable n)
    (polynomialGaussian_even n) (polynomialGaussian_tendsto n) hab hhol hbound

end

theorem vertical_integral_eq_of_shifted_polynomial_gaussian_bound (q : ℝ) (n : ℕ) (hab : a≤b)
    (hhol : DifferentiableOn ℂ F {s : ℂ | a≤s.re ∧ s.re≤b})
    (hbound : ∀x∈Icc a b,∀t : ℝ,
      ‖F <| (x:ℂ)+t*I‖≤C*polynomialGaussian n (t+q)) :
    (∫t : ℝ,F ((a:ℂ)+t*I))=∫t : ℝ,F ((b:ℂ)+t*I) := by
  let G := fun s=>F <| s-(q:ℂ)*I
  have hg : DifferentiableOn ℂ G {s : ℂ | a≤s.re ∧ s.re≤b} := by
    apply hhol.comp (differentiable_id.sub_const <| (q:ℂ)*I).differentiableOn
    intro s hs
    simpa using hs
  have hbnd (x : ℝ) (hx : x∈Icc a b) (t : ℝ) :
      ‖G <| (x:ℂ)+t*I‖≤C*polynomialGaussian n t := by
    simpa only [G,show (x:ℂ)+t*I-(q:ℂ)*I=(x:ℂ)+(t-q)*I by ring,sub_add_cancel,Complex.ofReal_sub] using hbound x hx <| t-q
  have hi := vertical_integral_eq_of_polynomial_gaussian_bound G n hab hg hbnd
  have heq (x : ℝ) : (∫t : ℝ,G ((x:ℂ)+t*I))=∫t : ℝ,F ((x:ℂ)+t*I) := by
    have hg' : (fun t : ℝ=>G <| (x:ℂ)+t*I)=(fun t : ℝ=>F <| (x:ℂ)+(t+(-q))*I) := by
      funext t
      dsimp [G]
      congr 1
      ring
    rw [hg']
    simpa only [Complex.ofReal_add,Complex.ofReal_neg] using
      (integral_add_right_eq_self (fun t : ℝ=>F <| (x:ℂ)+t*I) (-q) (μ:=volume))
  simpa only [heq] using hi

end

lemma shifted_height_two (t q : ℝ) :
    (3+|t|)^2≤2*(3+|q|)^2*(1+|t+q|^2) := by
  have ht : |t|≤|t+q|+|q| := by
    calc
      _ ≤ |t+q|+|-q| := le_of_eq_of_le (by ring_nf) <| abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hq : 0≤|q| := abs_nonneg _
  have hb : (3+|t|)^2≤(3+|q|+|t+q|)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hs := sq_nonneg <| 3+|q|-|t+q|
  have hm : 0≤((3+|q|)^2-1)*|t+q|^2 := mul_nonneg (by nlinarith) <| sq_nonneg _
  nlinarith

end OAI.SevenEighths.Continuation
