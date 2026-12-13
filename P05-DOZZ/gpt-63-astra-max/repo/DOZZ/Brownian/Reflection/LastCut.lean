/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LateralMoments.UnitInverse
public import DOZZ.Brownian.Reflection.RtheorAnalytic
public import DOZZ.Brownian.ReflectionLastCutShift
public import DOZZ.Complex.Basic
public import DOZZ.DOZZAlgebra.ReflectionShifts
public import DOZZ.Roots.MeromorphicContinuation
public import Mathlib.Topology.Instances.Irrational

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# `R = R^DOZZ` from the shift equations

This is the argument of [KRV, §10.6]. Let
`ψ = R / R^DOZZ`, a meromorphic function on a strip around the real axis. The common `γ/2` shift
equation (`reflectionR_first_shift_meromorphic`) makes `ψ` periodic. The `2/γ` shift equations
(`reflectionR_dual_shift_unknown_constant`) make it quasi-periodic, with multiplier
`c_γ / c_γ^DOZZ`. On the physical interval `ψ` is the explicit positive ratio `reflectionDOZZRatio`,
so the multiplier is one. For irrational `γ²` the two periods are rationally independent, so `ψ` is
constant, and the endpoint normalizations `R(Q) = R^DOZZ(Q) = -1` force `ψ = 1`. Continuity of
both coefficients off the Gamma poles then gives equality at every pole-free physical charge. The
remaining couplings follow by continuity in `γ` (`reflection_endpoint_and_gamma_continuity`), since
couplings with irrational square accumulate at every `γ₀`.

The last two theorems prove both Brownian `R_theor` statements from the statements
`DOZZ.reflectionR_first_shift_meromorphic`, `DOZZ.reflectionR_dual_shift_unknown_constant` and
`DOZZ.reflection_endpoint_and_gamma_continuity`.
The three statements are taken verbatim as hypotheses at universe `0`. A reference equator
GFF and its GMC family supply the probability space, and witness independence moves every
coefficient onto one witness family.
-/

/-- The physical reflection interval is longer than the first period: `γ/2 + γ/2 < Q γ`. -/
theorem half_add_half_lt_Q {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) : γ / 2 + γ / 2 < Q γ := by
  unfold Q
  gcongr

/-- The first-shift denominator, in the form of the DOZZ shift. -/
def reflectionFirstShiftDenom (γ : ℝ) (w : ℂ) : ℂ :=
  lFun (-(γ ^ 2 / 4)) * lFun (γ * w / 2 - γ ^ 2 / 4) * lFun (2 + γ ^ 2 / 2 - γ * w / 2)

/-- The dual-shift denominator, in the form of the DOZZ dual shift. -/
def reflectionDualShiftDenom (γ : ℝ) (w : ℂ) : ℂ :=
  lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) * lFun (2 * w / γ) * lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * w / γ)

/-- The multiplier of the DOZZ dual shift. -/
def reflectionDOZZDualConst (γ μ : ℝ) : ℂ :=
  ((dozzBase γ μ : ℝ) : ℂ) ^ ((4 / γ ^ 2 : ℝ) : ℂ) / lFun ((4 / γ ^ 2 : ℝ) : ℂ)

/-- The first-shift denominator vanishes only on a codiscrete exceptional set. -/
theorem reflectionFirstShiftDenom_ne_zero {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∀ᶠ w in Filter.codiscrete ℂ, reflectionFirstShiftDenom γ w ≠ 0 := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hq : 0 < γ ^ 2 / 4 := by positivity
  have hq1 : γ ^ 2 / 4 < 1 := by linarith only [pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero]
  have h0 : lFun (-((γ : ℂ) ^ 2 / 4)) ≠ 0 := by
    refine lFun_ne_zero_of_forall_ne_int fun n hn => ?_
    have hn' : -(γ ^ 2 / 4) = n := by exact_mod_cast hn
    rcases lt_trichotomy n 0 with hlt | heq | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · rw [heq, Int.cast_zero] at hn'
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      linarith
  have h1 := eventually_affine_lFun_ne_zero (c := (γ : ℂ) / 2) (d := -((γ : ℂ) ^ 2 / 4))
    (div_ne_zero hγc two_ne_zero)
  have h2 := eventually_affine_lFun_ne_zero (c := -((γ : ℂ) / 2)) (d := 2 + (γ : ℂ) ^ 2 / 2)
    (neg_ne_zero.mpr (div_ne_zero hγc two_ne_zero))
  filter_upwards [h1, h2] with w hw1 hw2
  unfold reflectionFirstShiftDenom
  grind

/-- The dual-shift denominator vanishes only on a codiscrete exceptional set, when `4/γ²` is not
an integer. -/
theorem reflectionDualShiftDenom_ne_zero {γ : ℝ} (hγ : 0 < γ)
    (hγk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n) :
    ∀ᶠ w in Filter.codiscrete ℂ, reflectionDualShiftDenom γ w ≠ 0 := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have h0 : lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    refine lFun_ne_zero_of_forall_ne_int fun n hn => hγk (-n) ?_
    push_cast
    linarith only [(by exact_mod_cast hn)]
  filter_upwards [(eventually_affine_lFun_ne_zero (c := 2 / (γ : ℂ)) (d := 0)
    (div_ne_zero two_ne_zero hγc)), (eventually_affine_lFun_ne_zero (c := -(2 / (γ : ℂ)))
    (d := 2 + ((4 / γ ^ 2 : ℝ) : ℂ)) (neg_ne_zero.mpr (div_ne_zero two_ne_zero hγc)))] with w hw1 hw2
  unfold reflectionDualShiftDenom
  grind

/-- The DOZZ dual multiplier is nonzero when `4/γ²` is not an integer. -/
theorem reflectionDOZZDualConst_ne_zero {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hγk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n) : reflectionDOZZDualConst γ μ ≠ 0 := by
  refine div_ne_zero ?_ (lFun_ne_zero_of_forall_ne_int fun n hn => hγk n (by exact_mod_cast hn))
  exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
    exact_mod_cast (div_pos (by norm_num) (by positivity)).ne')).mpr (by exact_mod_cast (dozzBase_pos hγ hγ2 hμ).ne')

/-- Irrationality of `γ²` excludes integer values of `4/γ²`. -/
theorem four_div_sq_ne_int_of_irrational {γ : ℝ} (hγirr : Irrational (γ ^ 2)) (n : ℤ) :
    4 / γ ^ 2 ≠ n := by
  intro h
  have hγ1 : γ ≠ 0 := fun h0 => hγirr.ne_zero (by rw [h0]; ring)
  have hmul : γ ^ 2 * n = 4 := by
    rw [← h]
    field_simp
  refine hγirr ⟨4 / n, (Eq.symm ?_)⟩
  push_cast
  exact eq_div_of_mul_eq (by
    intro h0
    rw [h0, mul_zero] at hmul
    norm_num at hmul) hmul

/-- Two meromorphic functions on strips that agree on a real interval share their punctured germ
at every point of the smaller strip. -/
theorem eventuallyEq_nhdsNE_strip_of_eq_on_Ioo {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    {f g : ℂ → ℂ} (hf : MeromorphicOn f (horizontalStrip h₁))
    (hg : MeromorphicOn g (horizontalStrip h₂)) {a b : ℝ} (hab : a < b)
    (hfg : ∀ y ∈ Ioo a b, f y = g y) :
    ∀ z ∈ horizontalStrip (min h₁ h₂), f =ᶠ[𝓝[≠] z] g := by
  have hh := lt_min hh₁ hh₂
  have hsub₁ : horizontalStrip (min h₁ h₂) ⊆ horizontalStrip h₁ := fun z hz => by
    simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢
    grind
  have hsub₂ : horizontalStrip (min h₁ h₂) ⊆ horizontalStrip h₂ := fun z hz => by
    simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢
    grind
  have hx₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hmem : (((a + b) / 2 : ℝ) : ℂ) ∈ horizontalStrip (min h₁ h₂) :=
    ofReal_mem_horizontalStrip hh _
  exact eventuallyEq_nhdsNE_of_isPreconnected (convex_horizontalStrip _).isPreconnected
    (hf.mono_set hsub₁) (hg.mono_set hsub₂) hmem (eventuallyEq_nhdsNE_of_eq_on_Ioo hx₀ (hf _ (hsub₁ hmem)) (hg _ (hsub₂ hmem)) hfg)

/-- The quotient by the DOZZ coefficient of a solution of the first shift equation is
`γ/2`-periodic as a germ at every point. -/
theorem reflectionQuotient_period {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    {R : ℂ → ℂ}
    (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) =
        -(μ * Real.pi) * R z /
          (lFun (-(γ ^ 2) / 4) *
            lFun (γ * z / 2 - γ ^ 2 / 4) *
            lFun (2 + γ ^ 2 / 2 - (γ : ℂ) * z / 2))) (z : ℂ) :
    (fun w => R (w + ((γ / 2 : ℝ) : ℂ)) / reflectionDOZZ γ μ (w + ((γ / 2 : ℝ) : ℂ))) =ᶠ[𝓝[≠] z]
      fun w => R w / reflectionDOZZ γ μ w := by
  have hR : ∀ᶠ w in Filter.codiscrete ℂ,
      R (w - γ / 2) = -(μ * Real.pi) * R w / reflectionFirstShiftDenom γ w := by
    filter_upwards [hshift] with w hw
    rw [hw, reflectionFirstShiftDenom, neg_div]
  have hRD : ∀ᶠ w in Filter.codiscrete ℂ,
      reflectionDOZZ γ μ (w - γ / 2) =
        -(μ * Real.pi) * reflectionDOZZ γ μ w / reflectionFirstShiftDenom γ w := by
    filter_upwards [reflectionDOZZ_shift_b hγ hγ2 hμ] with w hw
    rw [hw, reflectionFirstShiftDenom]
  have hper := div_comp_sub_eq_of_shift (neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hμ.ne') (by exact_mod_cast Real.pi_ne_zero))) hR hRD (reflectionFirstShiftDenom_ne_zero hγ hγ2)
  have hcast : ((γ / 2 : ℝ) : ℂ) = γ / 2 := by push_cast; ring
  filter_upwards [eventually_nhdsNE_of_eventually_codiscrete (eventually_codiscrete_comp_add hper ((γ : ℂ) / 2)) z] with w hw
  grind

/-- **`R = R^DOZZ` at irrational `γ²`**, from the two reflection shift equations
(`DOZZ.reflectionR_first_shift_meromorphic`, `DOZZ.reflectionR_dual_shift_unknown_constant`) for
interpolants of the probabilistic coefficient along one witness family, continuity of `R̄` along
that family, and the endpoint limit `R → -1`. -/
theorem reflectionR_eq_reflectionDOZZ_of_shifts
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {R₁ R₂ : ℂ → ℂ}
    (hR₁ : MeromorphicOn R₁ {z | |z.im| < h₁}) (hR₂ : MeromorphicOn R₂ {z | |z.im| < h₂})
    (hR₁α : ∀ α : ℝ, γ / 2 < α → α < Q γ → R₁ (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ))
    (hR₂α : ∀ α : ℝ, γ / 2 < α → α < Q γ → R₂ (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ))
    (hshift₁ : ∀ᶠ z in codiscrete ℂ,
      R₁ (z - γ / 2) =
        -(μ * Real.pi) * R₁ z /
          (lFun (-(γ ^ 2) / 4) *
            lFun (γ * z / 2 - γ ^ 2 / 4) *
            lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    {c : ℂ}
    (hshift₂ : ∀ᶠ z in codiscrete ℂ,
      R₂ z = -c * R₂ (z + 2 / γ) /
        (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
          lFun (2 + 4 / γ ^ 2 - 2 * z / γ)))
    (hBar : ContinuousOn (fun α => reflectionBarR P γ α (B α) Z) (Ioo (γ / 2) (Q γ)))
    (hEnd : Tendsto (fun α => reflectionR P γ μ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 (-1)))
    {α : ℝ} (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) :
    (reflectionR P γ μ α (B α) Z : ℂ) = reflectionDOZZ γ μ (α : ℂ) := by
  have hQ : γ / 2 < Q γ := by linarith
  have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
  have hsub₁ : horizontalStrip (min h₁ h₂) ⊆ {z : ℂ | |z.im| < h₁} := fun z hz => by
    simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢
    grind
  set RD := reflectionDOZZ γ μ with hRD_def
  set F : ℂ → ℂ := fun w => R₁ w / RD w with hF_def
  have hFm :=
    (hR₁.mono_set hsub₁).div ((meromorphicOn_reflectionDOZZ γ μ hγ hγ2 hμ).mono_set
      (subset_univ _))
  -- the two interpolants share their punctured germs on the common strip
  have hR₁₂ :=
    eventuallyEq_nhdsNE_strip_of_eq_on_Ioo hh₁ hh₂ hR₁ hR₂ hQ
      (fun y hy => (hR₁α y hy.1 hy.2).trans (hR₂α y hy.1 hy.2).symm)
  -- first period `γ/2`
  have hp₁ : ∀ z ∈ horizontalStrip (min h₁ h₂),
      (fun w => F (w + (γ / 2 : ℝ))) =ᶠ[𝓝[≠] z] F :=
    fun z _ => reflectionQuotient_period hγ hγ2 hμ hshift₁ z
  -- dual quasi-period `2/γ`
  /- The quotient by the DOZZ coefficient of a solution of the dual shift equation with multiplier
`c` is quasi-periodic under `2/γ`, with multiplier `c / c^DOZZ`. -/
  have hdual :
      ∀ᶠ w in codiscrete ℂ, R₂ w / reflectionDOZZ γ μ w =
        c / reflectionDOZZDualConst γ μ * (R₂ (w + 2 / γ) / reflectionDOZZ γ μ (w + 2 / γ)) := by
    have hγk := four_div_sq_ne_int_of_irrational hγirr
    have hden : ∀ w : ℂ, lFun (-4 / γ ^ 2) * lFun (2 * w / γ) *
        lFun (2 + 4 / γ ^ 2 - 2 * w / γ) = reflectionDualShiftDenom γ w := by
      intro w
      unfold reflectionDualShiftDenom
      conv_lhs => lhs; lhs; rhs; equals -((4 / γ ^ 2 : ℝ) : ℂ) => push_cast; ring
      conv_lhs => arg 2; arg 1; equals 2 + (4 / γ ^ 2 : ℝ) - 2 * w / γ => push_cast; ring
    exact div_eq_mul_div_comp_add_of_shift (reflectionDOZZDualConst_ne_zero hγ hγ2 hμ hγk) (by
      filter_upwards [hshift₂] with w hw
      rw [hw, hden]) (by
      filter_upwards [reflectionDOZZ_shift_binv hγ hγ2 (fun k hk => hγk k (by exact_mod_cast hk)) hμ] with w hw
      rw [hw, reflectionDualShiftDenom, reflectionDOZZDualConst])
      (reflectionDualShiftDenom_ne_zero hγ hγk)
  set κ := c / reflectionDOZZDualConst γ μ with hκ_def
  have hq : ∀ z ∈ horizontalStrip (min h₁ h₂),
      F =ᶠ[𝓝[≠] z] fun w => κ * F (w + (2 / γ : ℝ)) := by
    intro z hz
    have hzT : z + (2 / γ : ℝ) ∈ horizontalStrip (min h₁ h₂) :=
      add_ofReal_mem_horizontalStrip hz _
    have h1 : F =ᶠ[𝓝[≠] z] fun w => R₂ w / RD w :=
      (hR₁₂ z hz).mono fun w hw => by
        show R₁ w / RD w = R₂ w / RD w
        rw [hw]
    filter_upwards [h1, ((tendsto_add_const_nhdsNE z _).eventually (hR₁₂ _ hzT)), eventually_nhdsNE_of_eventually_codiscrete hdual z] with w hw1 hw2 hw3
    rw [hw1, hw3]
    show κ * (R₂ (w + 2 / (γ : ℂ)) / RD (w + 2 / (γ : ℂ))) =
      κ * (R₁ (w + ((2 / γ : ℝ) : ℂ)) / RD (w + ((2 / γ : ℝ) : ℂ)))
    rw [hw2]
    push_cast; ring
  -- positivity and continuity on the physical interval force the multiplier to be one
  have hκ :=
    quasiPeriod_multiplier_eq_one hh hFm (by positivity)
      (fun z hz => (hp₁ z hz).symm) hq (half_add_half_lt_Q hγ hγ2) (continuousOn_reflectionDOZZRatio γ μ hγ hγ2 hμ _ hBar) (fun x hx => by
          obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range γ x hγ ⟨hx.1, hx.2⟩
          obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ ⟨hx.1, hx.2⟩
          exact div_pos_of_neg_of_neg
            (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hμ _)) hp) (reflectionBarR_positive_finite P γ x hγ hγ2 ⟨hx.1, hx.2⟩ (B x) Z (hData x hx.1 hx.2)).1) (Real.Gamma_pos_of_pos hp)) (Real.Gamma_pos_of_pos ht0))
            (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _) (realGamma_neg_neg_of_pos_lt_one ht0 ht1))) (fun x hx => show ∀ᶠ y : ℝ in 𝓝[≠] x, R₁ (y : ℂ) / reflectionDOZZ γ μ (y : ℂ) =
            (reflectionDOZZRatio γ μ y (reflectionBarR P γ y (B y) Z) : ℂ) by
            filter_upwards [reflectionPoleFree_eventually_nhdsNE hγ x,
              nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hpole hy
            exact hR₁α y hy.1 hy.2 ▸ reflectionR_div_reflectionDOZZ P γ μ y _ Z hγ hγ2 hμ ⟨hy.1, hy.2⟩ hpole)
  -- the two periods are rationally independent, so the quotient is constant
  obtain ⟨c₀, hc₀, -⟩ := meromorphicOn_strip_constant_of_dense_periods _ hh F hFm
    _ (2 / γ) (by positivity) (by positivity) (by
      intro q hq'
      have hsq : γ ^ 2 = (4 * q : ℚ) := by
        push_cast
        rw [← hq']
        field_simp
        norm_num
      exact hγirr ⟨4 * q, hsq.symm⟩) hp₁ (by
      intro z hz
      filter_upwards [hq z hz] with w hw
      rw [hw, hκ, one_mul])
  -- the endpoint normalizations identify the constant
  have hleft :=
    (tendsto_ofReal_nhdsNE (Q γ)).mono_left (nhdsWithin_mono _ fun y => ne_of_lt)
  have hconst : ∀ᶠ y : ℝ in 𝓝[<] (Q γ), F y = c₀ :=
    hleft.eventually (hc₀ _ (ofReal_mem_horizontalStrip hh _))
  have hnum : Tendsto (fun y : ℝ => (reflectionR P γ μ y (B y) Z : ℂ)) (𝓝[<] (Q γ))
      (𝓝 (-1)) := by
    have h := (Complex.continuous_ofReal.tendsto (-1)).comp hEnd
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h
    exact h
  have hden : Tendsto (fun y : ℝ => RD y) (𝓝[<] (Q γ)) (𝓝 (-1)) :=
    (reflectionDOZZ_tendsto_Q hγ hγ2 hμ).comp hleft
  have hratio : Tendsto (fun y : ℝ => F y) (𝓝[<] (Q γ)) (𝓝 1) := by
    have h := hnum.div hden (by norm_num)
    conv at h => arg 3; rhs; norm_num
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hQ] with y hy
    show (reflectionR P γ μ y (B y) Z : ℂ) / RD y = R₁ y / RD y
    rw [hR₁α y hy.1 hy.2]
  have hc₁ : c₀ = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun y hy => hy.symm)) hratio
  -- equality off the poles, by continuity of both coefficients
  have hone : ∀ᶠ y : ℝ in 𝓝[≠] α, F y = 1 := by
    have h := (tendsto_ofReal_nhdsNE α).eventually (hc₀ _ (ofReal_mem_horizontalStrip hh α))
    simpa only [hc₁] using h
  have heq : ∀ᶠ y : ℝ in 𝓝[≠] α, (reflectionR P γ μ y (B y) Z : ℂ) = RD (y : ℂ) := by
    filter_upwards [hone, reflectionPoleFree_eventually_nhdsNE hγ α,
      nhdsWithin_le_nhds (Ioo_mem_nhds hα.1 hα.2)] with y hy hpole hyI
    exact (hR₁α y hyI.1 hyI.2).symm ▸ (div_eq_one_iff_eq (reflectionDOZZ_ofReal_ne_zero γ μ y hγ hγ2 hμ ⟨hyI.1, hyI.2⟩ hpole)).mp hy
  exact tendsto_nhds_unique (((Complex.continuous_ofReal.continuousAt.comp (continuousAt_reflectionR_formula hγ hμ hα hPole
    (hBar.continuousAt (Ioo_mem_nhds hα.1 hα.2)))).tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    ((continuousAt_reflectionDOZZ_ofReal hγ hγ2 hμ hα hPole).tendsto.mono_left nhdsWithin_le_nhds)

/-- The positive integers form a closed subset of the reals. -/
theorem isClosed_range_natCast_succ : IsClosed (Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
  have h := Nat.isClosedEmbedding_coe_real.isClosedMap (Set.range (· + 1))
    (isClosed_discrete _)
  rwa [← Set.range_comp] at h

/-- The reflection exponent is continuous in the coupling constant at a fixed charge. -/
theorem continuousAt_reflectionExponent_gamma {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (α : ℝ) :
    ContinuousAt (reflectionExponent · α) γ₀ := by
  exact (continuousAt_const.mul (((continuousAt_const.div continuousAt_id hγ₀.ne').add
    (continuousAt_id.div_const 2)).sub continuousAt_const)).div continuousAt_id hγ₀.ne'

/-- Freedom from reflection poles is an open condition on the coupling constant. -/
theorem reflectionPoleFree_eventually_nhds_gamma {γ₀ α : ℝ} (hγ₀ : 0 < γ₀)
    (hPole : ReflectionPoleFree γ₀ α) : ∀ᶠ γ in 𝓝 γ₀, ReflectionPoleFree γ α := by
  filter_upwards [(continuousAt_reflectionExponent_gamma hγ₀ α).preimage_mem_nhds
    (isClosed_range_natCast_succ.isOpen_compl.mem_nhds (by
      rintro ⟨n, hn⟩
      exact hPole n hn.symm))] with γ hγ n hn
  grind

/-- The DOZZ base is continuous in the coupling constant on `(0, 2)`. -/
theorem continuousAt_dozzBase_gamma {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ < 2) (μ : ℝ) :
    ContinuousAt (dozzBase · μ) γ₀ := by
  conv_lhs => ext γ; rw [dozzBase, lFun_gammaSq_real, Complex.ofReal_re]
  have hq : 0 < γ₀ ^ 2 / 4 := by positivity
  have hq1 : 0 < 1 - γ₀ ^ 2 / 4 := by
    linarith only [pow_lt_pow_left₀ hγ₀2 hγ₀.le two_ne_zero]
  have hG1 : ContinuousAt (fun γ => Real.Gamma (γ ^ 2 / 4)) γ₀ := by
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma (fun m hm => by
      linarith)).continuousAt
      (by fun_prop)
  exact continuousAt_const.mul (hG1.div (ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma (fun m hm => by
    linarith)).continuousAt
    (by fun_prop)) (Real.Gamma_pos_of_pos hq1).ne')

/-- Off the Gamma poles, the DOZZ coefficient at a fixed real charge is continuous in the
coupling constant. -/
theorem continuousAt_reflectionDOZZ_gamma {γ₀ μ α : ℝ} (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ < 2)
    (hμ : 0 < μ) (hα : γ₀ / 2 < α ∧ α < Q γ₀) (hPole : ReflectionPoleFree γ₀ α) :
    ContinuousAt (reflectionDOZZ · μ (α : ℂ)) γ₀ := by
  refine ContinuousAt.congr ?_ (by
    filter_upwards [Ioo_mem_nhds hγ₀ hγ₀2] with γ hγ
    exact (reflectionDOZZ_ofReal γ μ α hγ.1 hγ.2 hμ).symm)
  apply Complex.continuous_ofReal.continuousAt.comp
  have hp := continuousAt_reflectionExponent_gamma hγ₀ α
  have ht : ContinuousAt (fun γ => γ * (Q γ - α) / 2) γ₀ := by
    exact (continuousAt_id.mul (((continuousAt_const.div continuousAt_id hγ₀.ne').add
      (continuousAt_id.div_const 2)).sub continuousAt_const)).div_const 2
  have hpos := (reflectionExponent_in_subcritical_range γ₀ α hγ₀ hα).2.1
  have htα := reflectionGammaArg_mem_Ioo hγ₀ hα
  have hbase : 0 < dozzBase γ₀ μ := dozzBase_pos hγ₀ hγ₀2 hμ
  have hG1 : ContinuousAt (fun γ => Real.Gamma (-(γ * (Q γ - α) / 2))) γ₀ := by
    have hs : ∀ m : ℕ, -(γ₀ * (Q γ₀ - α) / 2) ≠ -m := by
      intro m hm
      have hm' : γ₀ * (Q γ₀ - α) / 2 = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · rw [h0, Nat.cast_zero] at hm'; linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        linarith
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt ht.neg
  have hG2 : ContinuousAt (fun γ => Real.Gamma (γ * (Q γ - α) / 2)) γ₀ := by
    have hs : ∀ m : ℕ, γ₀ * (Q γ₀ - α) / 2 ≠ -m := by
      intro m hm
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith only [hm, this, htα.1]
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt ht
  have hG3 : ContinuousAt (fun γ => Real.Gamma (-reflectionExponent γ α)) γ₀ := by
    have hs : ∀ m : ℕ, -reflectionExponent γ₀ α ≠ -m := by
      intro m hm
      have hpm : reflectionExponent γ₀ α = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · rw [h0, Nat.cast_zero] at hpm; linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
        exact hPole k (by grind)
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hp.neg
  have hG4 : ContinuousAt (fun γ => Real.Gamma (reflectionExponent γ α)) γ₀ := by
    have hs : ∀ m : ℕ, reflectionExponent γ₀ α ≠ -m := by
      intro m hm
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith only [hm, this, hpos]
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hp
  have hpowb : ContinuousAt (fun γ => dozzBase γ μ ^ reflectionExponent γ α) γ₀ :=
    (continuousAt_dozzBase_gamma hγ₀ hγ₀2 μ).rpow hp (Or.inl hbase.ne')
  have hne2 : Real.Gamma (γ₀ * (Q γ₀ - α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos htα.1).ne'
  have hne4 : Real.Gamma (reflectionExponent γ₀ α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  fun_prop

/-- **Continuity extension in `γ`.** If the probabilistic coefficient along a witness family is
continuous on compact pole-free physical sets of `(γ, α)`
(`DOZZ.reflection_endpoint_and_gamma_continuity`), and equals the DOZZ coefficient whenever `γ²`
is irrational, then it equals the DOZZ coefficient at every pole-free physical pair. -/
theorem reflectionR_eq_reflectionDOZZ_of_irrational_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ) (hμ : 0 < μ)
    (B : ℝ → ℝ → Ω → BrownianPath × BrownianPath) (Z : ℝ → Ω → Measure ℝ)
    (hirr : ∀ γ : ℝ, 0 < γ → γ < 2 → Irrational (γ ^ 2) → ∀ α : ℝ, γ / 2 < α → α < Q γ →
      ReflectionPoleFree γ α →
        (reflectionR P γ μ α (B γ α) (Z γ) : ℂ) = reflectionDOZZ γ μ (α : ℂ))
    (hcont : ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) →
        (∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
          ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K)
    {γ₀ α₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ < 2) (hα₀ : γ₀ / 2 < α₀ ∧ α₀ < Q γ₀)
    (hPole : ReflectionPoleFree γ₀ α₀) :
    (reflectionR P γ₀ μ α₀ (B γ₀ α₀) (Z γ₀) : ℂ) = reflectionDOZZ γ₀ μ (α₀ : ℂ) := by
  /- Physicality of a fixed charge is an open condition on the coupling constant. -/
  have eventually_physical_gamma : ∀ᶠ γ in 𝓝 γ₀, 0 < γ ∧ γ < 2 ∧ γ / 2 < α₀ ∧ α₀ < Q γ := by
    filter_upwards [lt_mem_nhds hγ₀, gt_mem_nhds hγ₀2,
      (continuousAt_id.div_const 2).eventually_lt continuousAt_const hα₀.1,
      continuousAt_const.eventually_lt (by
        exact (continuousAt_const.div continuousAt_id hγ₀.ne').add (continuousAt_id.div_const 2)) hα₀.2] with γ h1 h2 h3 h4
    grind
  have hgood : ∀ᶠ γ in 𝓝 γ₀,
      (0 < γ ∧ γ < 2 ∧ γ / 2 < α₀ ∧ α₀ < Q γ) ∧ ReflectionPoleFree γ α₀ :=
    (eventually_physical_gamma).and (reflectionPoleFree_eventually_nhds_gamma hγ₀ hPole)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  have hKgood : ∀ q ∈ Icc (γ₀ - δ / 2) (γ₀ + δ / 2) ×ˢ ({α₀}),
      (0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) ∧ ReflectionPoleFree q.1 q.2 := by
    intro q hq
    have hq2 := hq.2
    refine hq2 ▸ hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hq.1.1, hq.1.2, hδ]
  have hRcont : ContinuousAt (fun γ => reflectionR P γ μ α₀ (B γ α₀) (Z γ)) γ₀ := by
    have hmaps : MapsTo (fun γ => (γ, α₀)) (Icc (γ₀ - δ / 2) (γ₀ + δ / 2))
        (Icc (γ₀ - δ / 2) (γ₀ + δ / 2) ×ˢ ({α₀})) :=
      fun γ hγ => ⟨hγ, rfl⟩
    exact ((hcont _ (isCompact_Icc.prod isCompact_singleton) (fun q hq => (hKgood q hq).1)
      (fun q hq => (hKgood q hq).2)).comp (Continuous.prodMk_left α₀).continuousOn hmaps).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hDcont := continuousAt_reflectionDOZZ_gamma hγ₀ hγ₀2 hμ hα₀ hPole
  have hne : NeBot (𝓝[{x : ℝ | Irrational x}] (γ₀ ^ 2)) :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_irrational _)
  /- Couplings with irrational square accumulate at every positive `γ₀`: along irrational
`x → γ₀²`, the square roots tend to `γ₀`. -/
  have hsqrt : Tendsto Real.sqrt (𝓝[{x : ℝ | Irrational x}] (γ₀ ^ 2)) (𝓝 γ₀) := by
    have h := (Real.continuous_sqrt.tendsto (γ₀ ^ 2)).mono_left
      (nhdsWithin_le_nhds (s := {x : ℝ | Irrational x}))
    rwa [Real.sqrt_sq hγ₀.le] at h
  have hpos : ∀ᶠ x in 𝓝[{x : ℝ | Irrational x}] (γ₀ ^ 2), 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by positivity))
  have h2 :=
    hDcont.tendsto.comp hsqrt
  refine tendsto_nhds_unique (((Complex.continuous_ofReal.continuousAt.comp hRcont).tendsto.comp hsqrt).congr' ?_) h2
  filter_upwards [hsqrt.eventually hgood, self_mem_nhdsWithin, hpos] with x hx hirrx hx0
  have hirr' : Irrational (Real.sqrt x ^ 2) := by
    rw [Real.sq_sqrt hx0.le]
    exact hirrx
  exact hirr _ hx.1.1 hx.1.2.1 hirr' α₀ hx.1.2.2.1 hx.1.2.2.2 hx.2

/-- Continuity on compact physical sets of `(γ, α)` gives continuity of every fixed-coupling slice
on the physical interval. -/
theorem continuousOn_slice_of_compact_physical {f : ℝ × ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2)
    (hf : ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) → ContinuousOn f K) :
    ContinuousOn (fun a => f (γ, a)) (Ioo (γ / 2) (Q γ)) := by
  intro a ha
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ a - γ / 2 ∧ m ≤ Q γ - a :=
    ⟨min (a - γ / 2) (Q γ - a), lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2), min_le_left _ _,
      min_le_right _ _⟩
  have hsub : Icc (a - m / 2) (a + m / 2) ⊆ Ioo (γ / 2) (Q γ) := fun b hb =>
    ⟨by grind, by grind⟩
  have hon := hf _ (isCompact_singleton.prod isCompact_Icc) (by
    intro q hq
    have h2 := hsub hq.2
    exact hq.1 ▸ ⟨hγ, hγ2, h2.1, h2.2⟩)
  exact ((hon.comp (Continuous.prodMk_right γ).continuousOn fun b hb => ⟨rfl, hb⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- **`R = R^DOZZ` off the poles**, from the statements
`DOZZ.reflectionR_first_shift_meromorphic`, `DOZZ.reflectionR_dual_shift_unknown_constant` and
`DOZZ.reflection_endpoint_and_gamma_continuity` (taken verbatim, at universe `0`). -/
theorem reflection_Rtheor_off_poles_of_shift_equations
    (hFirst : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
        (M : Ω → Measure ℂ) (γ μ : ℝ)
        (_ : 0 < γ) (_ : γ < 2) (_ : 0 < μ)
        (_ : IsEquatorGFF P X) (_ : IsGMCOf P X γ M),
        ∃ B : ℝ → Ω → BrownianPath ×
            BrownianPath,
          ∃ Z : Ω → Measure ℝ,
            IsSourceLateralProjection P X γ M Z ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                IsReflectionData P γ α (B α) Z) ∧
                ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
                  MeromorphicOn R {z | |z.im| < h} ∧
                  (∀ α : ℝ, γ / 2 < α → α < Q γ →
                    R (α : ℂ) =
                      (reflectionR P γ μ α (B α) Z : ℂ)) ∧
                  ∀ᶠ z in codiscrete ℂ,
                    R (z - γ / 2) =
                      -(μ * Real.pi) * R z /
                        (lFun (-(γ ^ 2) / 4) *
                          lFun (γ * z / 2 - γ ^ 2 / 4) *
                          lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hDual : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
        (M : Ω → Measure ℂ) (γ μ : ℝ)
        (_ : 0 < γ) (_ : γ < 2) (_ : Irrational (γ ^ 2)) (_ : 0 < μ)
        (_ : IsEquatorGFF P X) (_ : IsGMCOf P X γ M),
        ∃ B : ℝ → Ω → BrownianPath ×
            BrownianPath,
          ∃ Z : Ω → Measure ℝ,
            IsSourceLateralProjection P X γ M Z ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                IsReflectionData P γ α (B α) Z) ∧
                ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
                  MeromorphicOn R {z | |z.im| < h} ∧
                  (∀ α : ℝ, γ / 2 < α → α < Q γ →
                    R (α : ℂ) =
                      (reflectionR P γ μ α (B α) Z : ℂ)) ∧
                  ∃ cγ : ℂ, cγ ≠ 0 ∧
                    cγ = (γ ^ 2 / 4) * (μ * Real.pi) * R γ ∧
                    ∀ᶠ z in codiscrete ℂ,
                      R z = -cγ * R (z + 2 / γ) /
                        (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
                          lFun (2 + 4 / γ ^ 2 - 2 * z / γ)))
    (hCont : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ) (_ : IsEquatorGFF P X)
        (μ : ℝ) (_ : 0 < μ)
        (_ : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ)),
        ∃ B : ℝ → ℝ → Ω →
            BrownianPath × BrownianPath,
          ∃ Z : ℝ → Ω → Measure ℝ,
            (∀ γ, 0 < γ → γ < 2 →
              IsSourceLateralProjection P X γ (M γ) (Z γ) ∧
                ∀ α, γ / 2 < α → α < Q γ →
                  IsReflectionData P γ α (B γ α) (Z γ)) ∧
              (∀ γ, 0 < γ → γ < 2 →
                Tendsto (fun α : ℝ =>
                  reflectionBarR P γ α (B γ α) (Z γ))
                  (𝓝[<] (Q γ)) (𝓝 1) ∧
                Tendsto (fun α : ℝ =>
                  reflectionR P γ μ α (B γ α) (Z γ))
                  (𝓝[<] (Q γ)) (𝓝 (-1))) ∧
              (∀ K : Set (ℝ × ℝ), IsCompact K →
                (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) →
                  ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K ∧
                    ((∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
                      ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K)) ∧
              ∀ K : Set (ℝ × (Fin 3 → ℝ)), IsCompact K →
                (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧
                  ExtendedSeiberg3 q.1 (q.2 0) (q.2 1) (q.2 2)) →
                  ContinuousOn (fun q => unitVolumeStructureConstant P (M q.1) q.1
                    (q.2 0) (q.2 1) (q.2 2)) K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ α : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z) :
    (reflectionR P γ μ α B Z : ℂ) = reflectionDOZZ γ μ (α : ℂ) := by
  -- a reference equator GFF with its GMC family
  obtain ⟨-, Ω₀, _, P₀, X₀, -, hX₀, -⟩ := dozz_existence 1 one_pos one_lt_two
  have hMex : ∀ g : ℝ, ∃ M : Ω₀ → Measure ℂ, 0 < g → g < 2 → IsGMCOf P₀ X₀ g M := by
    intro g
    by_cases hg : 0 < g ∧ g < 2
    · obtain ⟨-, M, -, hM⟩ := equatorGFF_circle_average_GMC_exists P₀ X₀ hX₀ g hg.1 hg.2
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose M₀ hM₀ using hMex
  -- endpoint and continuity data (`hCont`) along one witness family
  obtain ⟨B₀, Z₀, hData₀, hEnd₀, hCont₀, -⟩ := hCont P₀ X₀ M₀ hX₀ μ hμ hM₀
  rw [reflectionR_eq_of_isReflectionData P P₀ γ μ α B Z (B₀ γ α) (Z₀ γ) hData
    ((hData₀ γ hγ hγ2).2 α hα.1 hα.2)]
  -- continuity in the coupling reduces to irrational `γ²`
  refine reflectionR_eq_reflectionDOZZ_of_irrational_of_continuousOn P₀ μ hμ B₀ Z₀ ?_
    (fun K hK hKphys => (hCont₀ K hK hKphys).2) hγ hγ2 hα hPole
  intro g hg hg2 hirr a ha1 ha2 hPole'
  have hD₀ :=
    (hData₀ g hg hg2).2
  -- the two shift laws (`hFirst`, `hDual`) for interpolants along their own witnesses
  obtain ⟨B₁, Z₁, -, hD₁, h₁, hh₁, R₁, hR₁, hR₁α, hshift₁⟩ :=
    hFirst P₀ X₀ _ g μ hg hg2 hμ hX₀ (hM₀ g hg hg2)
  obtain ⟨B₂, Z₂, -, hD₂, h₂, hh₂, R₂, hR₂, hR₂α, c, -, -, hshift₂⟩ :=
    hDual P₀ X₀ _ g μ hg hg2 hirr hμ hX₀ (hM₀ g hg hg2)
  -- witness independence moves both interpolants onto the reference family
  exact reflectionR_eq_reflectionDOZZ_of_shifts P₀ g μ hg hg2 hirr hμ (B₀ g) (Z₀ g) hD₀ hh₁ hh₂
    hR₁ hR₂ (fun b h1 h2 => by
      rw [hR₁α b h1 h2, reflectionR_eq_of_isReflectionData P₀ P₀ g μ b (B₁ b) Z₁ (B₀ g b) (Z₀ g)
        (hD₁ b h1 h2) (hD₀ b h1 h2)]) (fun b h1 h2 => by
      rw [hR₂α b h1 h2, reflectionR_eq_of_isReflectionData P₀ P₀ g μ b (B₂ b) Z₂ (B₀ g b) (Z₀ g)
        (hD₂ b h1 h2) (hD₀ b h1 h2)]) hshift₁ hshift₂ (continuousOn_slice_of_compact_physical
      hg hg2
      (fun K hK hKphys => (hCont₀ K hK hKphys).1)) (hEnd₀ g hg hg2).2 ⟨ha1, ha2⟩ hPole'

/-!
# The last-cut estimate for the two-sided reflection mass

Cutting at the negative-side last exit from `-c` discards exactly `exp(-γ c) D_c`, where `D_c` is
the half-line mass of the post-last-exit path against the reflected translated lateral measure
(`ReflectionLastCutShift`). The post-last-exit law and the random translation give `D_c` the law
of an entrance half-line mass, so its moments are uniform. No independence between the retained
and discarded masses is used. The increment steps are Bernoulli's inequality: the derivative at
the left endpoint for orders at most one, at the right endpoint for orders at least one; Hölder
then needs an inverse moment of the retained mass (through the initial unit block) or a positive
moment of the full mass.
-/

/-- Concavity increment for subunit powers: `(x + d)^p ≤ x^p + p d x^{p-1}`. -/
theorem ennreal_rpow_add_le_of_le_one {x d : ℝ≥0∞} (hx0 : 0 < x) (hx : x < ⊤) (hd : d < ⊤)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (x + d) ^ p ≤ x ^ p + ENNReal.ofReal p * d * x ^ (p - 1) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ x = ENNReal.ofReal a :=
    ⟨x.toReal, ENNReal.toReal_pos hx0.ne' hx.ne, (ENNReal.ofReal_toReal hx.ne).symm⟩
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 ≤ e ∧ d = ENNReal.ofReal e :=
    ⟨d.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hd.ne).symm⟩
  conv_lhs => equals ENNReal.ofReal ((a + e) ^ p) =>
    rw [← ENNReal.ofReal_add ha.le he]
    exact ENNReal.ofReal_rpow_of_pos (by linarith)
  conv_rhs => equals ENNReal.ofReal (a ^ p + p * e * a ^ (p - 1)) =>
    rw [ENNReal.ofReal_add (Real.rpow_nonneg ha.le p)
        (mul_nonneg (mul_nonneg hp.le he) (Real.rpow_nonneg ha.le _)),
      ENNReal.ofReal_mul (mul_nonneg hp.le he), ENNReal.ofReal_mul hp.le,
      ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos ha]
  apply ENNReal.ofReal_le_ofReal
  linarith [real_rpow_add_increment_le_subunit a e p ha he hp hp1]

/-- Convexity increment for superunit powers: `(x + d)^p ≤ x^p + p d (x + d)^{p-1}`. -/
theorem ennreal_rpow_add_le_of_one_le {x d : ℝ≥0∞} (hx0 : 0 < x) (hx : x < ⊤) (hd : d < ⊤)
    {p : ℝ} (hp1 : 1 ≤ p) :
    (x + d) ^ p ≤ x ^ p + ENNReal.ofReal p * d * (x + d) ^ (p - 1) := by
  obtain ⟨a, ha', rfl⟩ : ∃ a : ℝ, 0 < a ∧ x = ENNReal.ofReal a :=
    ⟨x.toReal, ENNReal.toReal_pos hx0.ne' hx.ne, (ENNReal.ofReal_toReal hx.ne).symm⟩
  have ha := ha'.le
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 ≤ e ∧ d = ENNReal.ofReal e :=
    ⟨d.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hd.ne).symm⟩
  have hp0 : 0 ≤ p := by linarith
  have hae : 0 ≤ a + e := by linarith
  conv_lhs => equals ENNReal.ofReal ((a + e) ^ p) =>
    rw [← ENNReal.ofReal_add ha he]
    exact ENNReal.ofReal_rpow_of_nonneg hae hp0
  conv_rhs => equals ENNReal.ofReal (a ^ p + p * e * (a + e) ^ (p - 1)) =>
    rw [← ENNReal.ofReal_add ha he,
      ENNReal.ofReal_add (Real.rpow_nonneg ha p)
        (mul_nonneg (mul_nonneg hp0 he) (Real.rpow_nonneg hae _)),
      ENNReal.ofReal_mul (mul_nonneg hp0 he), ENNReal.ofReal_mul hp0,
      ENNReal.ofReal_rpow_of_nonneg ha hp0, ENNReal.ofReal_rpow_of_nonneg hae (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  linarith [real_rpow_add_increment_le_superunit a e p ha' he hp1]

/-- The retained cut mass never exceeds the full mass. -/
theorem twoSidedReflectionCutMass_le_mass {Ω : Type*} (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    twoSidedReflectionCutMass γ c B Z ω ≤ twoSidedReflectionMass γ B Z ω := by
  unfold twoSidedReflectionCutMass twoSidedReflectionMass
  refine lintegral_mono fun s => ?_
  beta_reduce
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- The retained cut mass contains the initial positive unit block. -/
theorem initialUnitBlockMass_le_cutMass {Ω : Type*} (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    initialUnitBlockMass γ (B ω).1 (Z ω) ≤ twoSidedReflectionCutMass γ c B Z ω := by
  unfold initialUnitBlockMass twoSidedReflectionCutMass
  refine lintegral_mono fun t => ?_
  beta_reduce
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · simp only [ht, (neg_nonpos.mpr (NNReal.coe_nonneg _)).trans, and_self, dite_true, ite_true, twoSidedConditionedValue]
    exact le_rfl
  · simp [ht]

/-- The joined value of a pair of entrance paths is jointly measurable in the pair and the signed
time. -/
theorem measurable_uncurry_reflectionPairValue :
    Measurable (Function.uncurry reflectionPairValue) := by
  classical
  have heval : Measurable (fun z : (ℝ≥0 × BrownianPath) => z.2 z.1) :=
    by fun_prop
  let pos : (BrownianPath × BrownianPath) × ℝ → ℝ := fun z =>
    z.1.1 ⟨max z.2 0, le_max_right _ _⟩
  let neg : (BrownianPath × BrownianPath) × ℝ → ℝ := fun z =>
    z.1.2 ⟨max (-z.2) 0, le_max_right _ _⟩
  convert Measurable.ite (measurableSet_le measurable_const measurable_snd) (heval.comp ((by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
    ((⟨max z.2 0, le_max_right _ _⟩ : ℝ≥0), z.1.1)))) (heval.comp ((by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
    ((⟨max (-z.2) 0, le_max_right _ _⟩ : ℝ≥0), z.1.2)))) using 1
  funext z
  change (if hs : 0 ≤ z.2 then z.1.1 ⟨z.2, hs⟩ else z.1.2 ⟨-z.2, by linarith⟩) =
    (if 0 ≤ z.2 then pos z else neg z)
  grind

/-- The cut integrand: the exponential of the joined value, kept only to the right of `-L`, where
`L` is the last exit time of the negative-side path from `-c`. -/
def reflectionCutIntegrand (γ c : ℝ)
    (z : (BrownianPath × BrownianPath) × ℝ) : ℝ≥0∞ :=
  if -((negativeLastExitTime z.1.2 c : ℝ)) ≤ z.2 then
    ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1 z.2)) else 0

/-- The contribution of one finite translation shell to the cut mass. -/
def reflectionCutShell (γ c : ℝ) (n : ℕ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, reflectionCutIntegrand γ c (z.1, s) ∂
    (finiteRestrictionOnSet (translationShell n) z.2 : Measure ℝ)

/-- Each shell contribution is jointly measurable in the path pair and the lateral measure. -/
theorem measurable_reflectionCutShell (γ c : ℝ) (n : ℕ) :
    Measurable (reflectionCutShell γ c n) := by
  exact (measurable_lintegral_finiteMeasure_parameter
    (by
        exact Measurable.ite (measurableSet_le (measurable_negativeLastExitTime_joint.comp
          (measurable_const.prodMk (measurable_snd.comp measurable_fst))).coe_nnreal_real.neg measurable_snd)
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_uncurry_reflectionPairValue)))
          measurable_const)).comp (measurable_fst.prodMk ((measurable_finiteRestrictionOnSet _ (measurableSet_translationShell n)).comp
    measurable_snd))

/-- Integrating against a measure that is finite on every translation shell is the sum of the
integrals against the finite restrictions to the shells. -/
theorem lintegral_eq_tsum_finiteRestrictionOnSet_translationShell
    (f : ℝ → ℝ≥0∞) (μ : Measure ℝ) (hfin : ∀ n : ℕ, μ (translationShell n) < ⊤) :
    ∫⁻ s, f s ∂μ =
      ∑' n : ℕ, ∫⁻ s, f s ∂finiteRestrictionOnSet (translationShell n) μ := by
  have hshell (n : ℕ) : finiteRestrictionOnSet (translationShell n) μ =
      μ.restrict (translationShell n) := by
    simp [finiteRestrictionOnSet, hfin]
  trans ∫⁻ s, f s ∂Measure.sum (fun n => μ.restrict (translationShell n))
  · rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint
          measurableSet_translationShell,
      translationShell_iUnion, Measure.restrict_univ]
  exact Eq.trans (lintegral_sum_measure f _) (tsum_congr fun n => by rw [hshell n])

/-- The cut mass is almost everywhere measurable for a.e.-measurable inputs whose lateral
measure is almost surely finite on bounded intervals. -/
theorem twoSidedReflectionCutMass_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    AEMeasurable (twoSidedReflectionCutMass γ c B Z) P := by
  have hpair := hB.prodMk hZ
  have hsum : AEMeasurable
      (fun ω => ∑' n : ℕ, reflectionCutShell γ c n (B ω, Z ω)) P :=
    AEMeasurable.tsum fun n =>
      (measurable_reflectionCutShell γ c n).comp_aemeasurable hpair
  refine hsum.congr ?_
  filter_upwards [hfin] with ω hω
  have hshell (n : ℕ) :=
    lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hω _ _)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell
    _ _ hshell).symm

/-- The discarded post-last-exit half-line mass has the moments of the entrance half-line mass of
the negative-side path. -/
theorem postLastExit_entranceMass_rpow_lintegral_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν γ c q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsNegativeConditionedBrownianProcess P (fun ω => (B ω).2) ν)
    (hν : 0 < ν) (hc : 0 < c) (hZ : IsLateralGMCOf P γ Z) (hInd : IndepFun B Z P) :
    (∫⁻ ω, positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ω).2)
        (lastExitReflectedMeasure c B Z ω) ^ q ∂P) =
      ∫⁻ ω, positiveLateralMass γ (B ω).2 (Z ω) ^ q ∂P := by
  /- The post-last-exit negative-side path and reflected translated chaos have the same joint law
as the original negative-side path and lateral measure. This uses path-law preservation and the
independence of the lateral measure from the path; it asserts no independence between the cut and
discarded masses. -/
  have hlaw :
      P.map (fun ω =>
        (negativeConditionedPostLastExitPath c (B ω).2, lastExitReflectedMeasure c B Z ω)) =
        P.map (fun ω => ((B ω).2, Z ω)) := by
    let D : Ω → BrownianPath := fun ω => (B ω).2
    let U : Ω → BrownianPath := fun ω => negativeConditionedPostLastExitPath c (D ω)
    let M : Ω → Measure ℝ := lastExitReflectedMeasure c B Z
    let : IsProbabilityMeasure P := hZ.2.2.1
    have hD := hB.1
    have hU := (measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hD
    have hIndDZ := hInd.comp measurable_snd measurable_id
    have hTrans := lastExitReflectedMeasure_law_independent P γ c B Z hD hZ hIndDZ
    have hM := hTrans.1
    have hUIndM :=
      hTrans.2.2.comp (measurable_negativeConditionedPostLastExitPath c) measurable_id
    calc
      P.map (fun ω => (negativeConditionedPostLastExitPath c (B ω).2,
          lastExitReflectedMeasure c B Z ω)) = P.map (fun ω => (U ω, M ω)) := by
            rfl
      _ = (P.map U).prod (P.map M) := (indepFun_iff_map_prod_eq_prod_map_map hU hM).1 hUIndM
      _ = (P.map D).prod (P.map Z) := by rw [show P.map U = P.map D by
                                           exact Eq.trans (AEMeasurable.map_map_of_aemeasurable
                                             (measurable_negativeConditionedPostLastExitPath c).aemeasurable hD).symm (negativeConditioned_postLastExit_law ν c hν hc _ hB.2).2,
                                           hTrans.2.1]
    exact ((indepFun_iff_map_prod_eq_prod_map_map hD hZ.2.2.2.1).1 hIndDZ).symm
  let pair₁ : Ω → BrownianPath × Measure ℝ := fun ω =>
    (negativeConditionedPostLastExitPath c (B ω).2, lastExitReflectedMeasure c B Z ω)
  let pair₂ : Ω → BrownianPath × Measure ℝ := fun ω => ((B ω).2, Z ω)
  let F : BrownianPath × Measure ℝ → ℝ≥0∞ := fun z => positiveLateralMass γ z.1 z.2 ^ q
  have hpair₂ := hB.1.prodMk hZ.2.2.2.1
  have hloc : ∀ᵐ z ∂(P.map pair₂), LocallyFiniteOnTranslationWindows z.2 := by
    refine (ae_map_iff hpair₂ (measurableSet_locallyFiniteOnTranslationWindows.preimage measurable_snd)).mpr ?_
    filter_upwards [hZ.2.2.2.2.1] with ω hω n
    exact hω _ _
  have hfin : ∀ᵐ z ∂(P.map pair₂), ∀ a b : ℝ, z.2 (Ioc a b) < ⊤ := by
    filter_upwards [hloc] with z hz a b
    /- Finiteness on the standard windows gives finiteness on every bounded interval. -/
    obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
    refine lt_of_le_of_lt (measure_mono ?_) (hz n)
    intro x hx
    have ha := (le_max_left _ _).trans hn
    have hb := (le_max_right _ _).trans hn
    constructor
    · have := neg_abs_le a
      linarith [hx.1]
    · have := le_abs_self b
      linarith [hx.2]
  have hF : AEMeasurable F (P.map pair₂) :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (positiveLateralMass_aemeasurable_of_finite _ γ Prod.fst Prod.snd
        measurable_fst.aemeasurable measurable_snd.aemeasurable hfin)
  refine Eq.trans rfl ?_
  refine Eq.trans (lintegral_map' (by
    exact hlaw ▸ hF) (((measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hB.1).prodMk
      (lastExitReflectedMeasure_law_independent P γ c B Z hB.1 hZ (hInd.comp measurable_snd measurable_id)).1)).symm ?_
  refine Eq.trans ?_ rfl
  refine Eq.trans ?_ (lintegral_map' hF hpair₂)
  erw [hlaw]

/-- The discarded post-last-exit mass, as a function of the sample. -/
def lastCutDiscardMass {Ω : Type*} (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (ω : Ω) : ℝ≥0∞ :=
  positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ω).2)
    (lastExitReflectedMeasure c B Z ω)

/-- The full mass is the retained cut mass plus `exp(-γ c)` times the discarded mass. -/
theorem twoSidedReflectionMass_eq_cut_add_discard {Ω : Type*} (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    twoSidedReflectionMass γ B Z ω = twoSidedReflectionCutMass γ c B Z ω +
      ENNReal.ofReal (Real.exp (-γ * c)) * lastCutDiscardMass γ c B Z ω := by
  rw [twoSidedReflectionMass_eq_cut_add_tail,
    twoSidedReflectionTailMass_eq_postLastExit_entranceMass γ c B Z ω]
  rfl

/-- The discarded mass is almost everywhere measurable for conditioned reflection inputs. -/
theorem lastCutDiscardMass_aemeasurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable (fun ω => (B ω).2) P) (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun (fun ω => (B ω).2) Z P) :
    AEMeasurable (lastCutDiscardMass γ c B Z) P := by
  exact positiveLateralMass_aemeasurable_of_finite P γ _ _ ((measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hB) (lastExitReflectedMeasure_law_independent P γ c B Z hB hZ hInd).1 (by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    /- Reflection and translation keep bounded intervals finite. -/
    unfold lastExitReflectedMeasure
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioc]
    refine lt_of_le_of_lt (measure_mono ?_) (hω (-b - (negativeLastExitTime (B ω).2 c : ℝ))
      (-a - (negativeLastExitTime (B ω).2 c : ℝ)))
    grind)

/-- Hölder bound for a product of a mass and a real power of another mass, with conjugate
exponents `r` and `r/(r-1)`. -/
theorem lintegral_mul_rpow_le_holder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D X : Ω → ℝ≥0∞) (hD : AEMeasurable D P) (hX : AEMeasurable X P) (r e : ℝ) (hr : 1 < r) :
    (∫⁻ ω, D ω * X ω ^ e ∂P) ≤
      (∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) *
        (∫⁻ ω, X ω ^ (e * (r / (r - 1))) ∂P) ^ (1 / (r / (r - 1))) := by
  have heq : (∫⁻ ω, (X ω ^ e) ^ (r / (r - 1)) ∂P) = ∫⁻ ω, X ω ^ (e * (r / (r - 1))) ∂P := by
    apply lintegral_congr
    intro ω
    rw [← ENNReal.rpow_mul]
  simpa [Pi.mul_apply, heq] using ENNReal.lintegral_mul_le_Lp_mul_Lq P ((Real.holderConjugate_iff_eq_conjExponent hr).mpr rfl) hD (hX.pow_const e)

/-- One-step moment increment across the last cut, for a single order `p`, from three moment
bounds: the discarded mass at order `r`, the retained mass at the negative order `(p-1) r'`
(subunit `p`) and the full mass at order `(p-1) r'` (superunit `p`). -/
theorem lastCut_moment_le_add
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ≥0∞) (hk : k < ⊤)
    (J Jc D : Ω → ℝ≥0∞) (hJ : AEMeasurable J P) (hJc : AEMeasurable Jc P)
    (hD : AEMeasurable D P) (hsplit : ∀ᵐ ω ∂P, J ω = Jc ω + k * D ω)
    (hJcpos : ∀ᵐ ω ∂P, 0 < Jc ω) (hJfin : ∀ᵐ ω ∂P, J ω < ⊤) (hDfin : ∀ᵐ ω ∂P, D ω < ⊤)
    (p r : ℝ) (hp : 0 < p) (hr : 1 < r) :
    (∫⁻ ω, J ω ^ p ∂P) ≤ (∫⁻ ω, Jc ω ^ p ∂P) +
      ENNReal.ofReal p * k * ((∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) *
        (∫⁻ ω, (if p ≤ 1 then Jc ω else J ω) ^ ((p - 1) * (r / (r - 1))) ∂P) ^
          (1 / (r / (r - 1)))) := by
  set G : Ω → ℝ≥0∞ := fun ω => if p ≤ 1 then Jc ω else J ω with hG
  have hGm : AEMeasurable G P := by
    by_cases hp1 : p ≤ 1
    · simpa [hG, hp1] using hJc
    · simpa [hG, hp1] using hJ
  have hpoint : ∀ᵐ ω ∂P, J ω ^ p ≤ Jc ω ^ p + ENNReal.ofReal p * k * (D ω * G ω ^ (p - 1)) := by
    filter_upwards [hsplit, hJcpos, hJfin, hDfin] with ω hs hpos hfin hdfin
    have hJcfin := lt_of_le_of_lt (hs ▸ le_self_add) hfin
    have hkd := ENNReal.mul_lt_top hk hdfin
    by_cases hp1 : p ≤ 1
    · have h := ennreal_rpow_add_le_of_le_one hpos hJcfin hkd hp hp1
      rw [hs]
      refine le_of_le_of_eq h ?_
      rw [show G ω = Jc ω by grind]
      ring
    · rw [hs]
      refine le_of_le_of_eq (ennreal_rpow_add_le_of_one_le hpos hJcfin hkd (le_of_lt (not_le.mp hp1))) ?_
      rw [show G ω = J ω by grind, ← hs]
      ring
  trans (∫⁻ ω, Jc ω ^ p ∂P) + ENNReal.ofReal p * k * ∫⁻ ω, D ω * G ω ^ (p - 1) ∂P
  · refine le_of_le_of_eq (lintegral_mono_ae hpoint) ?_
    have hDG : AEMeasurable (fun ω => D ω * G ω ^ (p - 1)) P := hD.mul (hGm.pow_const _)
    rw [lintegral_add_left' (hJc.pow_const p), lintegral_const_mul'' _ hDG]
  gcongr
  exact lintegral_mul_rpow_le_holder P D G hD hGm r _ hr

/-- Negative powers of order `w ≤ w₀` are controlled by `1 + x^(-w₀)`. -/
theorem ennreal_rpow_neg_le_one_add (x : ℝ≥0∞) {w w₀ : ℝ} (hw : 0 ≤ w) (hww₀ : w ≤ w₀) :
    x ^ (-w) ≤ 1 + x ^ (-w₀) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow]
  exact ennreal_rpow_le_one_add_rpow _ hw hww₀

/-- A finite negative moment forces almost-sure positivity. -/
theorem ae_pos_of_lintegral_rpow_neg_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {w : ℝ} (hw : 0 < w)
    (h : (∫⁻ ω, X ω ^ (-w) ∂P) < ⊤) : ∀ᵐ ω ∂P, 0 < X ω := by
  filter_upwards [ae_lt_top' (hX.pow_const _) h.ne] with ω hω
  rcases eq_or_lt_of_le (zero_le : 0 ≤ X ω) with h0 | hpos
  · rw [← h0, ENNReal.zero_rpow_of_neg (by linarith)] at hω
    exact absurd hω (lt_irrefl _)
  · exact hpos

/-- A finite positive moment forces almost-sure finiteness. -/
theorem ae_lt_top_of_lintegral_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {q : ℝ} (hq : 0 < q)
    (h : (∫⁻ ω, X ω ^ q ∂P) < ⊤) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  filter_upwards [ae_lt_top' (hX.pow_const _) h.ne] with ω hω
  exact lt_top_iff_ne_top.mpr fun htop => by
    rw [htop, ENNReal.top_rpow_of_pos hq] at hω
    exact lt_irrefl _ hω

/-!
# Brownian reflection-mass moment estimates

The lateral unit-block inverse moments `∫⁻ (Z [0,1])^(-v) < ⊤` (all `v > 0`) are the single input
the conditional moment estimates of this directory leave open. They give the uniform inverse
moments of the conditioned unit-block mass, the last-cut moment bound, and, through almost-sure
nonvanishing of the lateral chaos, the zero-drift moment limits and the endpoint limit `R → -1`
([KRV, Lemma 3.3], [KRV, §12.3]).
-/

/-- A lateral GMC is almost surely nonzero: its unit-block mass has finite inverse moments. -/
theorem lateralGMC_ne_zero_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) : ∀ᵐ ω ∂P, Z ω ≠ 0 := by
  have hm : AEMeasurable (Z · (Icc 0 1)) P :=
    (Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1
  filter_upwards [ae_pos_of_lintegral_rpow_neg_lt_top hm one_pos
    (lateralGMC_unit_inverse_moment_lt_top P γ Z hZ 1 one_pos)] with ω hω h0
  rw [h0, Measure.coe_zero, Pi.zero_apply] at hω
  exact lt_irrefl 0 hω

/-- The last-cut estimate for the two-sided reflection integral; it does not assume that the
discarded and retained masses are independent. -/
theorem _root_.DOZZ.reflectionMass_lastCut_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (Kν Kp : Set ℝ)
    (hKν : IsCompact Kν) (hKp : IsCompact Kp)
    (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν ∈ Kν,
      0 < ν ∧ IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν ∈ Kν, IndepFun (B ν) Z P)
    (hp : ∀ p ∈ Kp, 0 < p ∧ p < 4 / γ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ν ∈ Kν, ∀ p ∈ Kp, ∀ c : ℝ, 0 ≤ c →
        0 ≤
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) p ∂P).toReal -
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionCutMass γ c (B ν) Z ω) p ∂P).toReal ∧
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) p ∂P).toReal -
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionCutMass γ c (B ν) Z ω) p ∂P).toReal ≤
            C * Real.exp (-γ * c) := by
  /- The last-cut bound `DOZZ.reflectionMass_lastCut_bound`, from the lateral inverse unit
  moments. -/
  rcases Kν.eq_empty_or_nonempty with hKν0 | hKν0
  · exact ⟨0, le_rfl, fun ν hν => by simp [hKν0] at hν⟩
  rcases Kp.eq_empty_or_nonempty with hKp0 | hKp0
  · exact ⟨0, le_rfl, fun _ _ p hpK => by simp [hKp0] at hpK⟩
  have hP : IsProbabilityMeasure P := hZ.2.2.1
  -- the compact parameter ranges
  set ν₁ := sInf Kν with hν₁def
  set ν₂ := sSup Kν with hν₂def
  set p₁ := sInf Kp with hp₁def
  set p₂ := sSup Kp with hp₂def
  have hν₁ := (hB ν₁ (hKν.sInf_mem hKν0)).1
  have hνb : ∀ ν ∈ Kν, ν₁ ≤ ν ∧ ν ≤ ν₂ := fun ν hν =>
    ⟨csInf_le hKν.bddBelow hν, le_csSup hKν.bddAbove hν⟩
  have hpb : ∀ p ∈ Kp, p₁ ≤ p ∧ p ≤ p₂ := fun p hpK =>
    ⟨csInf_le hKp.bddBelow hpK, le_csSup hKp.bddAbove hpK⟩
  have hp₁ := (hp p₁ (hKp.sInf_mem hKp0)).1
  set M : ℝ := 4 / γ ^ 2 with hMdef
  have hp₂M := (hp p₂ (hKp.sSup_mem hKp0)).2
  have hγsq : γ ^ 2 < 4 := by
    have := pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero
    linarith only [this]
  have hM1 : 1 < M := by
    rw [hMdef, lt_div_iff₀ (by positivity)]
    linarith
  have hp₁₂ : p₁ ≤ p₂ := (hpb p₁ (hKp.sInf_mem hKp0)).2
  -- the Hölder exponent and its conjugate
  have hden : 0 < M - p₂ + 1 := by linarith
  have hfrac : M / (M - p₂ + 1) < M := by
    rcases le_or_gt p₂ 1 with h | h
    · bound
    · bound
  set r : ℝ := max ((1 + M) / 2) ((M / (M - p₂ + 1) + M) / 2) with hrdef
  have hr1 : 1 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrM : r < M := max_lt (by linarith) (by linarith)
  have hrfrac : M / (M - p₂ + 1) < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set r' : ℝ := r / (r - 1) with hr'def
  have hr'0 : 0 < r' := div_pos (by linarith) (by linarith)
  -- top order of the full mass, and top inverse order of the retained mass
  set sTop : ℝ := max p₂ ((p₂ - 1) * r') with hsTopdef
  set wTop : ℝ := max 1 ((1 - p₁) * r') with hwTopdef
  have hwTop0 : 0 < wTop := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- uniform moment bounds
  obtain ⟨CJ, hCJ, hCJb⟩ := twoSidedReflectionMass_rpow_lintegral_le_compact P γ ν₁ ν₂ sTop
    hγ hν₁ (lt_of_lt_of_le (lt_of_lt_of_le hp₁ hp₁₂) (le_max_left _ _)) (by
      refine max_lt hp₂M ?_
      rcases le_or_gt p₂ 1 with h | h
      · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr'0.le, hM1]
      · rw [hr'def, mul_div_assoc', div_lt_iff₀ (by linarith)]
        rw [div_lt_iff₀ hden] at hrfrac
        linarith) Z hZ
  obtain ⟨CD, hCD, hCDb⟩ := positiveLateralMass_rpow_lintegral_le_compact_drift P γ ν₁ ν₂ r
    hγ hν₁ (by linarith) Z hZ.2.2.2.1 (by
      filter_upwards [hZ.2.2.2.2.1] with ω hω a b
      exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (hω a b)) _ (lateralGMC_interval_nonnegative_moment_finite P γ Z hZ 0 1 r (by linarith) hrM) (by
      intro n
      have h := lateralGMC_interval_moment_translation_eq P γ Z hZ 0 1 r (n : ℝ)
      simp only [zero_add] at h
      rw [add_comm 1 (n : ℝ)] at h
      exact h.le)
  obtain ⟨C0, hC0, hC0b⟩ := initialUnitBlockMass_inverse_moment_le P γ ν₂ wTop hγ hwTop0 Z
    hZ.2.2.2.1 hZ.2.2.2.2.1
  set CI : ℝ≥0∞ := 1 + C0 * ∫⁻ ω, Z ω (Icc 0 1) ^ (-wTop) ∂P with hCIdef
  set A : ℝ≥0∞ := ENNReal.ofReal p₂ * (CD ^ (1 / r) * max CI CJ ^ (1 / r')) with hAdef
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCD.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (max_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top hC0 ((fun v hv => lateralGMC_unit_inverse_moment_lt_top P γ Z hZ v hv) wTop hwTop0)⟩) hCJ).ne))
  refine ⟨max CJ.toReal A.toReal, le_max_of_le_left ENNReal.toReal_nonneg, ?_⟩
  intro ν hν p hpK c hc
  obtain ⟨hν0, hBν⟩ := hB ν hν
  have hνr := hνb ν hν
  have hpr := hpb p hpK
  have hp0 := (hp p hpK).1
  set J : Ω → ℝ≥0∞ := (twoSidedReflectionMass γ (B ν) Z) with hJdef
  set Jc : Ω → ℝ≥0∞ := (twoSidedReflectionCutMass γ c (B ν) Z) with hJcdef
  have hJm := twoSidedReflectionMass_aemeasurable_of_lateral P γ (B ν) Z
    (aemeasurable_of_twoSidedConditioned hBν) hZ
  have hJpCJ :=
    hCJb ν hνr.1 hνr.2 p hp0.le (hpr.2.trans (le_max_left _ _)) _ hBν (hInd ν hν)
  have hJp := lt_of_le_of_lt hJpCJ hCJ
  have hJcle : (∫⁻ ω, Jc ω ^ p ∂P) ≤ ∫⁻ ω, J ω ^ p ∂P :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (twoSidedReflectionCutMass_le_mass γ c _ Z ω) hp0.le
  have hJcp := lt_of_le_of_lt hJcle hJp
  refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono hJp.ne hJcle), ?_⟩
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · -- no cut: the difference is at most the full moment
    rw [← hc0, mul_zero, Real.exp_zero, mul_one]
    trans CJ.toReal
    · exact le_trans (sub_le_self _ ENNReal.toReal_nonneg) (ENNReal.toReal_mono hCJ.ne hJpCJ)
    exact le_max_left _ _
  · -- a genuine cut
    set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-γ * c)) with hkdef
    set D : Ω → ℝ≥0∞ := (lastCutDiscardMass γ c (B ν) Z) with hDdef
    have hIndDZ := (hInd ν hν).comp measurable_snd measurable_id
    have hDm :=
      lastCutDiscardMass_aemeasurable P γ c (B ν) Z hBν.2.1.1 hZ hIndDZ
    have hDr : (∫⁻ ω, D ω ^ r ∂P) ≤ CD := by
      erw [postLastExit_entranceMass_rpow_lintegral_eq P ν γ c r (B ν) Z hBν.2.1 hν0
        hcpos hZ (hInd ν hν)]
      exact hCDb ν hνr.1 hνr.2 _ hBν.2.1 hIndDZ
    -- inverse moments of the retained mass through the initial block
    have hblock := hC0b ν hνr.2 _ hBν.1
      ((hInd ν hν).comp measurable_fst measurable_id)
    have hJcpos : ∀ᵐ ω ∂P, 0 < Jc ω := by
      filter_upwards [ae_pos_of_lintegral_rpow_neg_lt_top (initialUnitBlockMass_aemeasurable P γ _ Z hBν.1.1 hZ.2.2.2.1 hZ.2.2.2.2.1) hwTop0 (lt_of_le_of_lt hblock (ENNReal.mul_lt_top hC0 ((fun v hv => lateralGMC_unit_inverse_moment_lt_top P γ Z hZ v hv) wTop hwTop0)))] with ω hω
      exact lt_of_lt_of_le hω (initialUnitBlockMass_le_cutMass γ c _ Z ω)
    have hJcinv : ∀ w : ℝ, 0 ≤ w → w ≤ wTop → (∫⁻ ω, Jc ω ^ (-w) ∂P) ≤ CI := by
      intro w hw hwle
      calc _
          ≤ ∫⁻ ω, (initialUnitBlockMass γ (B ν ω).1 (Z ω)) ^ (-w) ∂P :=
            lintegral_mono fun ω => ennreal_rpow_antitone_nonpos _ _ _
              (initialUnitBlockMass_le_cutMass γ c _ Z ω) (by linarith)
        _ ≤ ∫⁻ ω, 1 + initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ (-wTop) ∂P :=
            lintegral_mono fun ω => ennreal_rpow_neg_le_one_add _ hw hwle
        _ = 1 + ∫⁻ ω, initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ (-wTop) ∂P := by
            simp
        _ ≤ CI := add_le_add le_rfl hblock
    have hstep := lastCut_moment_le_add P k ENNReal.ofReal_lt_top J Jc D hJm (twoSidedReflectionCutMass_aemeasurable P γ c (B ν) Z
      (aemeasurable_of_twoSidedConditioned hBν) hZ.2.2.2.1 hZ.2.2.2.2.1) hDm (ae_of_all _ fun ω =>
      twoSidedReflectionMass_eq_cut_add_discard γ c (B ν) Z ω)
      hJcpos (ae_lt_top_of_lintegral_rpow_lt_top hJm hp0 hJp) (ae_lt_top_of_lintegral_rpow_lt_top hDm (by linarith) (lt_of_le_of_lt hDr hCD)) p r hp0 hr1
    -- the Hölder bracket is at most `A`
    have hbracket : ENNReal.ofReal p * k * ((∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) *
        (∫⁻ ω, (if p ≤ 1 then Jc ω else J ω) ^ ((p - 1) * (r / (r - 1))) ∂P) ^
          (1 / (r / (r - 1)))) ≤ k * A := by
      rw [hAdef, mul_comm _ k, mul_assoc]
      refine mul_le_mul_right ?_ k
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal hpr.2) (mul_le_mul'
        (ENNReal.rpow_le_rpow hDr (by positivity)) (ENNReal.rpow_le_rpow ?_ (by positivity)))
      by_cases hp1 : p ≤ 1
      · simp only [hp1, ite_true]
        rw [show (p - 1) * (r / (r - 1)) = -((1 - p) * r') by ring]
        refine (hJcinv _ (mul_nonneg (by linarith) hr'0.le) ?_).trans (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_right (by linarith) hr'0.le).trans (le_max_right _ _)
      · simp only [hp1, ite_false]
        refine le_trans ?_ (le_max_right _ _)
        exact hCJb ν hνr.1 hνr.2 _ (mul_nonneg (by linarith) hr'0.le)
          ((mul_le_mul_of_nonneg_right (by linarith) hr'0.le).trans (le_max_right _ _))
          _ hBν (hInd ν hν)
    have hfinal :=
      hstep.trans (add_le_add le_rfl hbracket)
    have hkA : k * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
    have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hJcp, hkA⟩).ne hfinal
    rw [ENNReal.toReal_add hJcp.ne hkA.ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    calc (∫⁻ ω, J ω ^ p ∂P).toReal - (∫⁻ ω, Jc ω ^ p ∂P).toReal
        ≤ Real.exp (-γ * c) * A.toReal := by linarith
      _ ≤ max CJ.toReal A.toReal * Real.exp (-γ * c) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The law-level Brownian/GMC input to [KRV, Lemma 10.6], with small power `ν/γ`. The local
epsilon domain and zero-mode evaluation are handled in `structureConstant_lastone_limit`;
this declaration states only the conditioned integral limit. -/
theorem _root_.DOZZ.lastone_brownian_smallPower_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (Z : Ω → Measure ℝ)
    (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν : ℝ, 0 < ν → IndepFun (B ν) Z P) :
    Tendsto (fun ν =>
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have _consumed := hγ2
  /- `ν/γ`-moments at the zero-drift endpoint, assuming the lateral measure is almost surely
nonzero (`DOZZ.lastone_brownian_smallPower_limit` plus that input). -/
  exact twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero P γ 1 hγ one_pos Z B
    (fun ν hν _ => hB ν hν) hZ (fun ν hν _ => hInd ν hν) (lateralGMC_ne_zero_ae P γ Z hZ) _ (by
      have hc : Continuous (· / γ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds))
    (fun ν hν => (div_pos hν hγ).le)

/-- The consequence of `reflectionMoment_zeroDrift_tendsto_one` for the full reflection
coefficient: `R(α)→−1` as `α↑Q`. -/
theorem reflectionR_tendsto_Q
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) :
    Tendsto (fun α : ℝ => reflectionR P γ μ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
  have _consumed := hγ2
  have hQ : γ / 2 < Q γ := by
    unfold Q
    have h2 := div_pos two_pos hγ
    linarith
  /- The full coefficient tends to `-1` at `Q`, assuming the lateral measure is almost surely
nonzero (`DOZZ.reflectionR_tendsto_Q` plus that input). -/
  have hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0 := lateralGMC_ne_zero_ae P γ Z (hData ((γ / 2 + Q γ) / 2) (by linarith) (by linarith)).2.1
  have hν₁ : 0 < Q γ - γ / 2 := by rw [show Q γ - γ / 2 = 2 / γ by unfold Q; ring]; positivity
  have hdata : ∀ ν : ℝ, 0 < ν → ν < Q γ - γ / 2 →
      IsReflectionData P γ (Q γ - ν) (B (Q γ - ν)) Z := fun ν hν hν₁ =>
    hData _ (by linarith) (by linarith)
  have hMoment := twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero P γ (Q γ - γ / 2) hγ hν₁ Z
    (fun ν => B (Q γ - ν))
    (fun ν hν hν₁' => by simpa using (hdata ν hν hν₁').1) (hdata _ (half_pos hν₁) (half_lt_self hν₁)).2.1
    (fun ν hν hν₁' => (hdata ν hν hν₁').2.2) hZpos _ (by
      have hc : Continuous (2 * · / γ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds))
    (fun ν hν => (div_pos (mul_pos two_pos hν) hγ).le)
  exact reflectionR_tendsto_Q_of_zeroDriftMoment P γ μ hγ hμ B Z hMoment

end DOZZ.Proofs
