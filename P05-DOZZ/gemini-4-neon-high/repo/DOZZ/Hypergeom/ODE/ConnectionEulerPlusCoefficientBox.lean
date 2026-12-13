/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionEulerPlusCoefficient
public import DOZZ.Hypergeom.ODE.ConnectionEulerSecondCoefficientBox

/-! Holomorphic continuation of both powered connection coefficients from real Euler boxes. -/

@[expose] public section

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

private lemma real_ball_avoids_int (q r : ℝ) (k : ℤ) (h1 : (k : ℝ) < q - r) (h2 : q + r < (k : ℝ) + 1) :
    Metric.ball (q : ℂ) r ⊆ gaussConnectionIntegerRangeᶜ := by
  rintro _ hz ⟨n, rfl⟩
  have hd : |(n : ℝ) - q| < r := by
    have h := Metric.mem_ball.mp hz
    rw [dist_eq_norm, show (n : ℂ) - (q : ℂ) = (((n : ℝ) - q : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hle : n ≤ k ∨ k + 1 ≤ n := by omega
  rcases hle with h | h
  · have : (n : ℝ) ≤ k := by exact_mod_cast h
    linarith [(abs_lt.mp hd).1]
  · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith [(abs_lt.mp hd).2]

private lemma eq_on_ball_of_real_Ioo {f g : ℂ → ℂ} {q r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (q : ℂ) r))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (q : ℂ) r))
    (heq : ∀ x ∈ Ioo (q - r / 2) (q + r / 2), f (x : ℂ) = g (x : ℂ)) :
    ∀ z ∈ Metric.ball (q : ℂ) r, f z = g z := by
  have hcl : (q : ℂ) ∈ closure ({z | f z = g z} \ {(q : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set d := min (ε / 2) (r / 4)
    have hd : 0 < d := lt_min (half_pos hε) (by positivity)
    refine ⟨((q + d : ℝ) : ℂ), ⟨heq (q + d) ⟨by linarith [min_le_right (ε / 2) (r / 4)],
      by linarith [min_le_right (ε / 2) (r / 4)]⟩, fun h => by
        have := Complex.ofReal_injective (Set.mem_singleton_iff.mp h); linarith⟩, ?_⟩
    rw [dist_eq_norm, show (q : ℂ) - ((q + d : ℝ) : ℂ) = -(d : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact hf.eqOn_of_preconnected_of_mem_closure hg (convex_ball (q : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) hcl

private lemma eq_on_box_of_real_box {f g : ℂ × ℂ × ℂ → ℂ}
    {qC rC qD rD qA rA : ℝ} (hrC : 0 < rC) (hrD : 0 < rD) (hrA : 0 < rA)
    (hSC : Metric.ball (qC : ℂ) rC ⊆ gaussConnectionIntegerRangeᶜ)
    (hTC : Metric.ball (qD : ℂ) rD ⊆ gaussConnectionIntegerRangeᶜ)
    (hf : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ f p)
    (hg : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ g p)
    (hreal : ∀ c ∈ Ioo (qC - rC / 2) (qC + rC / 2),
      ∀ δ ∈ Ioo (qD - rD / 2) (qD + rD / 2),
      ∀ a ∈ Ioo (qA - rA / 2) (qA + rA / 2),
        f (gaussConnectionCoordinates c δ a) = g (gaussConnectionCoordinates c δ a)) :
    ∀ c ∈ Metric.ball (qC : ℂ) rC, ∀ δ ∈ Metric.ball (qD : ℂ) rD, ∀ a ∈ Metric.ball (qA : ℂ) rA,
      f (gaussConnectionCoordinates c δ a) = g (gaussConnectionCoordinates c δ a) := by
  have hmem {q r x : ℝ} (_hr : 0 < r) (hx : x ∈ Ioo (q - r / 2) (q + r / 2)) :
      (x : ℂ) ∈ Metric.ball (q : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - (q : ℂ) = ((x - q : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcoord : ∀ {c δ a : ℂ}, c ∈ Metric.ball (qC : ℂ) rC → δ ∈ Metric.ball (qD : ℂ) rD →
      gaussConnectionCoordinates c δ a ∈ gaussConnectionParameterDomain := fun hc hδ => by
    have hp : _ ∧ _ := ⟨hSC hc, hTC hδ⟩
    simpa [gaussConnectionCoordinates, gaussConnectionParameterDomain,
      gaussConnectionIntegerRange, eq_comm] using hp
  have han {F : ℂ × ℂ × ℂ → ℂ} (hF : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ F p)
      {S : Set ℂ} (hS : IsOpen S) {φ : ℂ → ℂ × ℂ × ℂ}
      (hφ : ∀ z ∈ S, DifferentiableAt ℂ φ z ∧ φ z ∈ gaussConnectionParameterDomain) :
      AnalyticOnNhd ℂ (fun z => F (φ z)) S :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => ((hF _ (hφ z hz).2).comp z (hφ z hz).1).differentiableWithinAt) hS
  have hC : ∀ δ ∈ Ioo (qD - rD / 2) (qD + rD / 2), ∀ a ∈ Ioo (qA - rA / 2) (qA + rA / 2),
      ∀ c ∈ Metric.ball (qC : ℂ) rC, f (gaussConnectionCoordinates c δ a) = g (gaussConnectionCoordinates c δ a) :=
    fun δ hδ a ha => eq_on_ball_of_real_Ioo hrC
      (han hf Metric.isOpen_ball fun c hc => ⟨by dsimp [gaussConnectionCoordinates]; fun_prop, hcoord hc (hmem hrD hδ)⟩)
      (han hg Metric.isOpen_ball fun c hc => ⟨by dsimp [gaussConnectionCoordinates]; fun_prop, hcoord hc (hmem hrD hδ)⟩)
      fun c hc => hreal c hc δ hδ a ha
  have hD : ∀ c ∈ Metric.ball (qC : ℂ) rC, ∀ a ∈ Ioo (qA - rA / 2) (qA + rA / 2),
      ∀ δ ∈ Metric.ball (qD : ℂ) rD, f (gaussConnectionCoordinates c δ a) = g (gaussConnectionCoordinates c δ a) :=
    fun c hc a ha => eq_on_ball_of_real_Ioo hrD
      (han hf Metric.isOpen_ball fun δ hδ => ⟨by dsimp [gaussConnectionCoordinates]; fun_prop, hcoord hc hδ⟩)
      (han hg Metric.isOpen_ball fun δ hδ => ⟨by dsimp [gaussConnectionCoordinates]; fun_prop, hcoord hc hδ⟩)
      fun δ hδ => hC δ hδ a ha c hc
  intro c hc δ hδ a ha
  exact eq_on_ball_of_real_Ioo hrA
    (han hf Metric.isOpen_ball (φ := fun a' => gaussConnectionCoordinates c δ a')
      fun _ _ => ⟨by dsimp [gaussConnectionCoordinates]; fun_prop, hcoord hc hδ⟩)
    (han hg Metric.isOpen_ball (φ := fun a' => gaussConnectionCoordinates c δ a')
      fun _ _ => ⟨by dsimp [gaussConnectionCoordinates]; fun_prop, hcoord hc hδ⟩)
    (fun a' ha' => hD c hc a' ha' δ hδ) a ha

/-- The real first-coefficient identity extends to an open complex parameter box by applying the
one-variable identity theorem successively in `c`, `δ`, and `a`. -/
theorem connectionPlusFirstCramer_eq_gamma_on_open_box
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) :
    ∀ c ∈ Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ),
      ∀ δ ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ),
        ∀ a ∈ Metric.ball (1 / 4 : ℂ) (1 / 8 : ℝ),
          connectionPlusFirstCramerCoefficient H (gaussConnectionCoordinates c δ a) =
            gaussConnectionPlusGammaCoefficient₁ (gaussConnectionCoordinates c δ a) := by
  have hSC := real_ball_avoids_int (3 / 4) (1 / 8) 0 (by norm_num) (by norm_num)
  have hTC := real_ball_avoids_int (1 / 4) (1 / 8) 0 (by norm_num) (by norm_num)
  have h := eq_on_box_of_real_box (qC := 3 / 4) (rC := 1 / 8) (qD := 1 / 4) (rD := 1 / 8)
    (qA := 1 / 4) (rA := 1 / 8) (by norm_num) (by norm_num) (by norm_num) hSC hTC
    (fun _ hp => connectionPlusFirstCramerCoefficient_differentiableAt hH hp)
    (fun _ hp => gaussConnectionPlusGammaCoefficient₁_differentiableAt hp) fun c hc δ hδ a ha => by
      have hcM : (c : ℂ) ∈ Metric.ball ((3 / 4 : ℝ) : ℂ) (1 / 8) := by
        rw [Metric.mem_ball, dist_eq_norm, show (c : ℂ) - ((3 / 4 : ℝ) : ℂ) = ((c - 3 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hc.1, hc.2]
      have hδM : (δ : ℂ) ∈ Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 8) := by
        rw [Metric.mem_ball, dist_eq_norm, show (δ : ℂ) - ((1 / 4 : ℝ) : ℂ) = ((δ - 1 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hδ.1, hδ.2]
      have hr := connectionPlusFirstCramer_eq_gamma_of_real hH a (c - δ - a) c
        (by linarith [hc.1, hc.2, ha.1, ha.2]) (by linarith [hδ.1, hδ.2, ha.1, ha.2])
        (by linarith [hδ.1]) (hSC hcM) (by rw [show c - a - (c - δ - a) = δ by ring]; exact hTC hδM)
      simpa [gaussConnectionCoordinates] using hr
  simpa [Complex.ofReal_div] using h

/-- The second midpoint Cramer coefficient agrees with its Gamma value on a nonempty complex
open box. -/
theorem connectionPlusSecondCramer_eq_gamma_on_open_box
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) :
    ∀ c ∈ Metric.ball (3 / 4 : ℂ) (1 / 8 : ℝ),
      ∀ δ ∈ Metric.ball (-(1 / 4 : ℂ)) (1 / 16 : ℝ),
        ∀ a ∈ Metric.ball (1 / 2 : ℂ) (1 / 16 : ℝ),
          connectionPlusSecondCramerCoefficient H (gaussConnectionCoordinates c δ a) =
            gaussConnectionPlusGammaCoefficient₂ (gaussConnectionCoordinates c δ a) := by
  have hSC := real_ball_avoids_int (3 / 4) (1 / 8) 0 (by norm_num) (by norm_num)
  have hTC := real_ball_avoids_int (-(1 / 4)) (1 / 16) (-1) (by norm_num) (by norm_num)
  have h := eq_on_box_of_real_box (qC := 3 / 4) (rC := 1 / 8) (qD := -(1 / 4)) (rD := 1 / 16)
    (qA := 1 / 2) (rA := 1 / 16) (by norm_num) (by norm_num) (by norm_num) hSC hTC
    (fun _ hp => connectionPlusSecondCramerCoefficient_differentiableAt hH hp)
    (fun _ hp => gaussConnectionPlusGammaCoefficient₂_differentiableAt hp) fun c hc δ hδ a ha => by
      have hcM : (c : ℂ) ∈ Metric.ball ((3 / 4 : ℝ) : ℂ) (1 / 8) := by
        rw [Metric.mem_ball, dist_eq_norm, show (c : ℂ) - ((3 / 4 : ℝ) : ℂ) = ((c - 3 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hc.1, hc.2]
      have hδM : (δ : ℂ) ∈ Metric.ball ((-(1 / 4) : ℝ) : ℂ) (1 / 16) := by
        rw [Metric.mem_ball, dist_eq_norm, show (δ : ℂ) - ((-(1 / 4) : ℝ) : ℂ) = ((δ - -(1 / 4) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hδ.1, hδ.2]
      have hr := connectionPlusSecondCramer_eq_gamma_of_real hH a (c - δ - a) c
        (by linarith [hc.1, hc.2, ha.1, ha.2]) (by linarith [hδ.1, hδ.2, ha.1, ha.2])
        (by linarith [ha.2]) (by linarith [hc.1, hc.2, hδ.1, hδ.2, ha.1, ha.2])
        (by linarith [hδ.2]) (hSC hcM) (by rw [show c - a - (c - δ - a) = δ by ring]; exact hTC hδM)
      simpa [gaussConnectionCoordinates] using hr
  simpa [Complex.ofReal_div] using h

end DOZZ.Proofs
