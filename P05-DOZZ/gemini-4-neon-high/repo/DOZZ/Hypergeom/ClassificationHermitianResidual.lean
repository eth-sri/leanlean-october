/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ClassificationHermitianWirtingerExpansion

@[expose] public section

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- Each conjugate Cramer coefficient has constant coordinates in any global analytic Gauss
fundamental pair on the slit plane. -/
theorem realGaussCramer_conjugates_have_constant_basis_coordinates
    (a b c : ℝ) (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f gaussCutPlane)
    (hg : AnalyticOnNhd ℂ g gaussCutPlane)
    (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator (a : ℂ) (b : ℂ) (c : ℂ) f z = 0)
    (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator (a : ℂ) (b : ℂ) (c : ℂ) g z = 0)
    (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∃ u v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
      star (gaussCramerCoefficient₁ T f g z) = u.1 * f z + u.2 * g z ∧
      star (gaussCramerCoefficient₂ T f g z) = v.1 * f z + v.2 * g z := by
  have hconjAnalytic := realGaussCramer_conjugates_analytic a b c T hT hf hg hODEf hODEg hW
  have hcoeff := realGaussCramerCoefficients_wirtingerZ_eq_zero a b c T hT hf hg hODEf hODEg hW
  let α : ℂ → ℂ := gaussCramerCoefficient₁ T f g
  let β : ℂ → ℂ := gaussCramerCoefficient₂ T f g
  let p : ℂ → ℂ := fun w => ((c : ℂ) - w * ((a : ℂ) + b + 1)) / (w * (1 - w))
  let q : ℂ → ℂ := fun w => (a : ℂ) * b / (w * (1 - w))
  let res (γ : ℂ → ℂ) : ℂ → ℂ := fun w =>
    wirtingerBar (fun u => wirtingerBar γ u) w + star (p w) * wirtingerBar γ w - star (q w) * γ w
  have hres_zero : ∀ z ∈ gaussCutPlane, res α z = 0 ∧ res β z = 0 := fun z hz => by
    have hzReg := gaussCutPlane_subset_regularPlane hz
    have hden : z * (1 - z) ≠ 0 := mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
    have hdenAt : DifferentiableAt ℂ (fun w : ℂ => w * (1 - w)) z :=
      differentiableAt_id.mul (differentiableAt_id.const_sub 1)
    have hpAt : DifferentiableAt ℂ p z :=
      ((differentiableAt_const _).sub (differentiableAt_id.mul (differentiableAt_const _))).div hdenAt hden
    have hqAt : DifferentiableAt ℂ q z := (differentiableAt_const _).div hdenAt hden
    have hpStarAt : DifferentiableAt ℝ (fun w => star (p w)) z :=
      (Complex.differentiable_conj.differentiableAt (x := p z)).comp z (hpAt.restrictScalars ℝ)
    have hqStarAt : DifferentiableAt ℝ (fun w => star (q w)) z :=
      (Complex.differentiable_conj.differentiableAt (x := q z)).comp z (hqAt.restrictScalars ℝ)
    have hpStarZ := wirtingerZ_star_eq_zero_of_differentiableAt hpAt
    have hqStarZ := wirtingerZ_star_eq_zero_of_differentiableAt hqAt
    have hres_props {γ : ℂ → ℂ} (hγAt : DifferentiableAt ℝ γ z) (hγz : wirtingerZ γ z = 0)
        (hγConj : AnalyticOnNhd ℂ (fun w => star (γ w)) gaussCutPlane) :
        DifferentiableAt ℝ (res γ) z ∧ wirtingerZ (res γ) z = 0 := by
      have hBAt := differentiableAt_wirtingerBar_of_analytic_conjugate gaussCutPlane_isOpen hγConj hz
      have hBBAt := differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate gaussCutPlane_isOpen hγConj hz
      have hBZ := wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate gaussCutPlane_isOpen hγConj hz
      have hBBZ := wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate gaussCutPlane_isOpen hγConj hz
      refine ⟨(hBBAt.add (hpStarAt.mul hBAt)).sub (hqStarAt.mul hγAt), ?_⟩
      rw [show res γ = fun w => ((fun u => wirtingerBar (fun v => wirtingerBar γ v) u) +
          (fun u => star (p u)) * (fun u => wirtingerBar γ u)) w - ((fun u => star (q u)) * γ) w from rfl,
        wirtingerZ_sub (hBBAt.add (hpStarAt.mul hBAt)) (hqStarAt.mul hγAt)]
      change wirtingerZ (fun w => wirtingerBar (fun v => wirtingerBar γ v) w +
          ((fun u => star (p u)) * (fun u => wirtingerBar γ u)) w) z -
        wirtingerZ (fun w => star (q w) * γ w) z = 0
      rw [wirtingerZ_add hBBAt (hpStarAt.mul hBAt),
        show wirtingerZ ((fun u => star (p u)) * (fun u => wirtingerBar γ u)) z =
          wirtingerZ (fun w => star (p w) * wirtingerBar γ w) z from rfl,
        wirtingerZ_mul hpStarAt hBAt, wirtingerZ_mul hqStarAt hγAt,
        hBBZ, hpStarZ, hBZ, hqStarZ, hγz]; simp
    obtain ⟨hαAt, hαz, hβAt, hβz⟩ := hcoeff z hz
    obtain ⟨hR₁At, hR₁Z⟩ := hres_props hαAt hαz hconjAnalytic.1
    obtain ⟨hR₂At, hR₂Z⟩ := hres_props hβAt hβz hconjAnalytic.2
    have hE0 : f z * res α z + g z * res β z = 0 :=
      realGaussCramer_conjugate_pde_expansion a b c T hT hf hg hODEf hODEg hW z hz
    have hfAt := (hf z hz).differentiableAt; have hgAt := (hg z hz).differentiableAt
    let E : ℂ → ℂ := fun w => f w * res α w + g w * res β w
    have hEzero : E =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw using
        realGaussCramer_conjugate_pde_expansion a b c T hT hf hg hODEf hODEg hW w hw
    have hEderiv : wirtingerZ E z = 0 :=
      (wirtingerZ_congr_of_eventuallyEq (((hfAt.restrictScalars ℝ).mul hR₁At).add
        ((hgAt.restrictScalars ℝ).mul hR₂At)) (differentiableAt_const (0 : ℂ)) hEzero).trans (by simp [wirtingerZ])
    have hE1 : deriv f z * res α z + deriv g z * res β z = 0 := by
      rw [show E = (fun w => (f * res α) w + (g * res β) w) from rfl,
        wirtingerZ_add ((hfAt.restrictScalars ℝ).mul hR₁At) ((hgAt.restrictScalars ℝ).mul hR₂At)] at hEderiv
      have hL : wirtingerZ (f * res α) z = deriv f z * res α z := by
        change wirtingerZ (fun w => f w * res α w) z = _
        rw [wirtingerZ_mul (hfAt.restrictScalars ℝ) hR₁At, hR₁Z, wirtingerZ_eq_deriv_of_differentiableAt hfAt]; ring
      have hR : wirtingerZ (g * res β) z = deriv g z * res β z := by
        change wirtingerZ (fun w => g w * res β w) z = _
        rw [wirtingerZ_mul (hgAt.restrictScalars ℝ) hR₂At, hR₂Z, wirtingerZ_eq_deriv_of_differentiableAt hgAt]; ring
      rwa [hL, hR] at hEderiv
    have h1 : gaussCramerWronskian f g z * res α z = 0 := by
      dsimp [gaussCramerWronskian]; linear_combination deriv g z * hE0 - g z * hE1
    have h2 : gaussCramerWronskian f g z * res β z = 0 := by
      dsimp [gaussCramerWronskian]; linear_combination f z * hE1 - deriv f z * hE0
    exact ⟨(mul_eq_zero.mp h1).resolve_left (hW z hz), (mul_eq_zero.mp h2).resolve_left (hW z hz)⟩
  have hode {γ : ℂ → ℂ} (hγConj : AnalyticOnNhd ℂ (fun w => star (γ w)) gaussCutPlane)
      (hγRes : ∀ z ∈ gaussCutPlane, res γ z = 0) :
      ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator (a : ℂ) (b : ℂ) (c : ℂ) (fun w => star (γ w)) z = 0 := fun z hz => by
    let A : ℂ → ℂ := fun w => star (γ w)
    have hbar := wirtingerBar_eq_star_deriv_of_star_differentiableAt (hγConj z hz).differentiableAt rfl
    have hbarbar := wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate gaussCutPlane_isOpen hγConj hz
    have hc := congrArg star (hγRes z hz)
    simp only [res, p, q, star_add, star_sub, star_mul, star_zero, star_star, hbar, hbarbar] at hc
    have hzReg := gaussCutPlane_subset_regularPlane hz
    have hden : z * (1 - z) ≠ 0 := mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
    dsimp [gaussHolomorphicOperator]
    simp only [Complex.star_def] at hc ⊢
    have hmul := congrArg (fun x => z * (1 - z) * x) hc
    rw [mul_zero, mul_sub, mul_add, mul_left_comm (z * (1 - z)), mul_div_cancel₀ _ hden,
      mul_left_comm (z * (1 - z)), mul_div_cancel₀ _ hden] at hmul
    linear_combination hmul
  obtain ⟨u, hu, _⟩ := gauss_two_solution_span_unique (a : ℂ) (b : ℂ) (c : ℂ) f g
    hf.differentiableOn hg.differentiableOn hODEf hODEg hW
    (fun z => star (α z)) hconjAnalytic.1.differentiableOn (hode hconjAnalytic.1 fun z hz => (hres_zero z hz).1)
  obtain ⟨v, hv, _⟩ := gauss_two_solution_span_unique (a : ℂ) (b : ℂ) (c : ℂ) f g
    hf.differentiableOn hg.differentiableOn hODEf hODEg hW
    (fun z => star (β z)) hconjAnalytic.2.differentiableOn (hode hconjAnalytic.2 fun z hz => (hres_zero z hz).2)
  exact ⟨u, v, fun z hz => ⟨hu z hz, hv z hz⟩⟩

end DOZZ.Proofs
