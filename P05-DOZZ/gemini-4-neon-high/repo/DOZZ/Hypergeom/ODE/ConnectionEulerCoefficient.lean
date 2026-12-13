/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionEulerSeries
public import DOZZ.Hypergeom.ODE.ConnectionEndpointLimits
public import DOZZ.Hypergeom.ODE.ConnectionGammaCoefficients

/-! Evaluation of the first zero-basis connection coefficient from the real Euler integral. -/

@[expose] public section

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

/-- The real first-coefficient identity extends to an open complex parameter box by applying the
one-variable identity theorem successively in `c`, `δ`, and `a`. -/
theorem connectionMinusFirstCramer_eq_gamma_on_open_box
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) :
    ∀ c ∈ Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ),
      ∀ δ ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ),
        ∀ a ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ),
          connectionMinusFirstCramerCoefficient H
              (gaussConnectionCoordinates c δ a) =
            gaussConnectionMinusGammaCoefficient₁ (gaussConnectionCoordinates c δ a) := by
  let f := connectionMinusFirstCramerCoefficient H
  let g := gaussConnectionMinusGammaCoefficient₁
  have hballInt (q r : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hr : r < min q (1 - q)) :
      Metric.ball (q : ℂ) r ⊆ gaussConnectionIntegerRangeᶜ := fun z hz ⟨n, hn⟩ => by
    subst z
    have hdist : |(n : ℝ) - q| < r := by
      have hb := Metric.mem_ball.mp hz
      rwa [dist_eq_norm, show (n : ℂ) - (q : ℂ) = (((n : ℝ) - q : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hb
    have hlow : min q (1 - q) ≤ |(n : ℝ) - q| := by
      rcases (by omega : n ≤ 0 ∨ 1 ≤ n) with h | h
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; exact (min_le_left _ _).trans (by linarith)
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; exact (min_le_right _ _).trans (by linarith)
    linarith
  have hSCInt : Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ) ⊆ gaussConnectionIntegerRangeᶜ := by
    simpa [Complex.ofReal_div] using hballInt (3 / 4) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hTCInt : Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ) ⊆ gaussConnectionIntegerRangeᶜ := by
    simpa [Complex.ofReal_div] using hballInt (1 / 4) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hcoord {c δ a : ℂ} (hc : c ∈ Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ))
      (hδ : δ ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ)) :
      gaussConnectionCoordinates c δ a ∈ gaussConnectionParameterDomain := by
    have hp : c ∈ gaussConnectionIntegerRangeᶜ ∧ δ ∈ gaussConnectionIntegerRangeᶜ := ⟨hSCInt hc, hTCInt hδ⟩
    simpa [gaussConnectionCoordinates, gaussConnectionParameterDomain, gaussConnectionIntegerRange, eq_comm] using hp
  have hrealMem {lo q hi r x : ℝ} (h1 : q - r ≤ lo) (h2 : hi ≤ q + r) (hx : x ∈ Ioo lo hi) :
      (x : ℂ) ∈ Metric.ball (q : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - (q : ℂ) = ((x - q : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hext (F G : ℂ → ℂ) (q r lo hi : ℝ) (hr : 0 < r) (hlo : lo < q) (hhi : q < hi)
      (hF : AnalyticOnNhd ℂ F (Metric.ball (q : ℂ) r)) (hG : AnalyticOnNhd ℂ G (Metric.ball (q : ℂ) r))
      (heq : ∀ x ∈ Ioo lo hi, F (x : ℂ) = G (x : ℂ)) :
      ∀ z ∈ Metric.ball (q : ℂ) r, F z = G z := by
    refine hF.eqOn_of_preconnected_of_mem_closure hG (convex_ball (q : ℂ) r).isPreconnected
      (Metric.mem_ball_self hr) (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    let d := min (ε / 2) ((hi - q) / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    refine ⟨((q + d : ℝ) : ℂ), ⟨heq (q + d) ⟨by linarith, by linarith [min_le_right (ε / 2) ((hi - q) / 2)]⟩,
      fun h => by have := Complex.ofReal_injective (Set.mem_singleton_iff.mp h); linarith⟩, ?_⟩
    rw [dist_eq_norm, show (q : ℂ) - ((q + d : ℝ) : ℂ) = -(d : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hrealEq : ∀ c ∈ Ioo (11 / 16 : ℝ) (13 / 16), ∀ δ ∈ Ioo (3 / 16 : ℝ) (5 / 16),
      ∀ a ∈ Ioo (3 / 16 : ℝ) (5 / 16),
      f (gaussConnectionCoordinates (c : ℂ) (δ : ℂ) (a : ℂ)) =
        g (gaussConnectionCoordinates (c : ℂ) (δ : ℂ) (a : ℂ)) := by
    intro c hc δ hδ a ha
    let b := c - δ - a
    have ha0 : 0 < a := by linarith [ha.1]
    have hb0 : 0 < b := by dsimp [b]; linarith [hc.1, hδ.2, ha.2]
    have hδ0 : 0 < c - a - b := by dsimp [b]; linarith [hδ.1]
    have hcb : 0 < c - b := by linarith
    have hca : 0 < c - a := by linarith
    have hc0 : 0 < c := by linarith
    have hp : ((a : ℂ), (b : ℂ), (c : ℂ)) ∈ gaussConnectionParameterDomain := by
      have h' := hcoord (a := (a : ℂ))
        (by simpa [Complex.ofReal_div] using hrealMem (q := 3 / 4) (r := 1 / 8) (by norm_num) (by norm_num) hc)
        (by simpa [Complex.ofReal_div] using hrealMem (q := 1 / 4) (r := 1 / 8) (by norm_num) (by norm_num) hδ)
      simpa [gaussConnectionCoordinates, b] using h'
    have hEulerVal : Tendsto (fun x : ℝ => ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) *
        (realGaussEulerKernelIntegral a b c x : ℂ)) (𝓝[Iio 1] 1)
        (𝓝 ((Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) : ℝ) : ℂ)) := by
      convert Complex.continuous_ofReal.continuousAt.tendsto.comp
        (realGaussEulerKernelIntegral_tendsto_gauss_value a b c ha0 hb0 hδ0) using 1
      funext x; exact (Complex.ofReal_mul _ _).symm
    have hF : Tendsto (fun x : ℝ => gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) (𝓝[Iio 1] 1)
        (𝓝 ((Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) : ℝ) : ℂ)) := by
      refine hEulerVal.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)),
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio (1 : ℝ)] 1, x ∈ Iio 1)] with x hx hx1
      simpa [gaussFMinus, realGaussEulerKernelIntegral] using realGaussEulerIntegral_eq_family hH a b c x ha0 hb0 hcb hx hx1
    have hcoeff := connectionMinusFirstCramer_eq_of_endpoint_limit hH hp
      (by rw [show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]; exact hδ0) hF
    have hGamma : ((Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) : ℝ) : ℂ) =
        g ((a : ℂ), (b : ℂ), (c : ℂ)) := by
      dsimp [g, gaussConnectionMinusGammaCoefficient₁]
      rw [show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; ring,
        show (c : ℂ) - (a : ℂ) = ((c - a : ℝ) : ℂ) by push_cast; ring,
        show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal c, Complex.Gamma_ofReal (c - a - b),
        Complex.Gamma_ofReal (c - a), Complex.Gamma_ofReal (c - b)]
      push_cast; field_simp [(Real.Gamma_pos_of_pos hc0).ne', (Real.Gamma_pos_of_pos hδ0).ne',
        (Real.Gamma_pos_of_pos hca).ne', (Real.Gamma_pos_of_pos hcb).ne']
    simpa [f, g, gaussConnectionCoordinates, b] using hcoeff.trans hGamma
  have hC (δ : ℝ) (hδ : δ ∈ Ioo (3 / 16 : ℝ) (5 / 16)) (a : ℝ) (ha : a ∈ Ioo (3 / 16 : ℝ) (5 / 16)) :
      ∀ c ∈ Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ),
        f (gaussConnectionCoordinates c (δ : ℂ) (a : ℂ)) = g (gaussConnectionCoordinates c (δ : ℂ) (a : ℂ)) := by
    have hδC : (δ : ℂ) ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ) := by
      simpa [Complex.ofReal_div] using hrealMem (q := 1 / 4) (r := 1 / 8) (by norm_num) (by norm_num) hδ
    have hcd (c : ℂ) : DifferentiableAt ℂ (fun c => gaussConnectionCoordinates c (δ : ℂ) (a : ℂ)) c := by
      unfold gaussConnectionCoordinates; fun_prop
    simpa [Complex.ofReal_div] using hext (fun c => f (gaussConnectionCoordinates c (δ : ℂ) (a : ℂ)))
      (fun c => g (gaussConnectionCoordinates c (δ : ℂ) (a : ℂ))) (3 / 4) (1 / 8) (11 / 16) (13 / 16)
      (by norm_num) (by norm_num) (by norm_num)
      (DifferentiableOn.analyticOnNhd (fun c hc => (DifferentiableAt.comp (g := f) (f := fun c => gaussConnectionCoordinates c (δ : ℂ) (a : ℂ)) c
        (connectionMinusFirstCramerCoefficient_differentiableAt hH (hcoord (by simpa [Complex.ofReal_div] using hc) hδC)) (hcd c)).differentiableWithinAt) Metric.isOpen_ball)
      (DifferentiableOn.analyticOnNhd (fun c hc => (DifferentiableAt.comp (g := g) (f := fun c => gaussConnectionCoordinates c (δ : ℂ) (a : ℂ)) c
        (gaussConnectionMinusGammaCoefficient₁_differentiableAt (hcoord (by simpa [Complex.ofReal_div] using hc) hδC)) (hcd c)).differentiableWithinAt) Metric.isOpen_ball)
      fun c hc => hrealEq c hc δ hδ a ha
  have hD (c : ℂ) (hc : c ∈ Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ)) (a : ℝ) (ha : a ∈ Ioo (3 / 16 : ℝ) (5 / 16)) :
      ∀ δ ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ),
        f (gaussConnectionCoordinates c δ (a : ℂ)) = g (gaussConnectionCoordinates c δ (a : ℂ)) := by
    have hdd (δ : ℂ) : DifferentiableAt ℂ (fun δ => gaussConnectionCoordinates c δ (a : ℂ)) δ := by
      unfold gaussConnectionCoordinates; fun_prop
    simpa [Complex.ofReal_div] using hext (fun δ => f (gaussConnectionCoordinates c δ (a : ℂ)))
      (fun δ => g (gaussConnectionCoordinates c δ (a : ℂ))) (1 / 4) (1 / 8) (3 / 16) (5 / 16)
      (by norm_num) (by norm_num) (by norm_num)
      (DifferentiableOn.analyticOnNhd (fun δ hδ => (DifferentiableAt.comp (g := f) (f := fun δ => gaussConnectionCoordinates c δ (a : ℂ)) δ
        (connectionMinusFirstCramerCoefficient_differentiableAt hH (hcoord hc (by simpa [Complex.ofReal_div] using hδ))) (hdd δ)).differentiableWithinAt) Metric.isOpen_ball)
      (DifferentiableOn.analyticOnNhd (fun δ hδ => (DifferentiableAt.comp (g := g) (f := fun δ => gaussConnectionCoordinates c δ (a : ℂ)) δ
        (gaussConnectionMinusGammaCoefficient₁_differentiableAt (hcoord hc (by simpa [Complex.ofReal_div] using hδ))) (hdd δ)).differentiableWithinAt) Metric.isOpen_ball)
      fun δ hδ => hC δ hδ a ha c hc
  intro c hc δ hδ
  have had (a : ℂ) : DifferentiableAt ℂ (fun a => gaussConnectionCoordinates c δ a) a := by
    unfold gaussConnectionCoordinates; fun_prop
  simpa [Complex.ofReal_div] using hext (fun a => f (gaussConnectionCoordinates c δ a))
    (fun a => g (gaussConnectionCoordinates c δ a)) (1 / 4) (1 / 8) (3 / 16) (5 / 16)
    (by norm_num) (by norm_num) (by norm_num)
    (DifferentiableOn.analyticOnNhd (fun a _ => (DifferentiableAt.comp (g := f) (f := fun a => gaussConnectionCoordinates c δ a) a
      (connectionMinusFirstCramerCoefficient_differentiableAt hH (hcoord hc hδ)) (had a)).differentiableWithinAt) Metric.isOpen_ball)
    (DifferentiableOn.analyticOnNhd (fun a _ => (DifferentiableAt.comp (g := g) (f := fun a => gaussConnectionCoordinates c δ a) a
      (gaussConnectionMinusGammaCoefficient₁_differentiableAt (hcoord hc hδ)) (had a)).differentiableWithinAt) Metric.isOpen_ball)
    fun a ha => hD c hc a ha δ hδ

end DOZZ.Proofs
