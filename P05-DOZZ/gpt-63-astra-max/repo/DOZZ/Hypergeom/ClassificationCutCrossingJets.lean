/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform

@[expose] public noncomputable section

namespace DOZZ.Proofs

/-! Gamma algebra for the real diagonal connection constraint. -/

/-- On the nondegenerate `K₂` locus, the coefficient ratio of [KRV, (Fundrelation)] solves the
undivided diagonal constraint. The proof retains the cases where a denominator Gamma is a pole: then
both the corresponding `K₁` factor and the totalized quotient vanish. -/
theorem gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero
    (a b c : ℝ) (hK₂ : gaussK₂ a b c ≠ 0) :
    gaussCoefficientRatio a b c * gaussK₂ a b c + gaussK₁ a b c = 0 := by
  let d : ℝ := Real.Gamma (c - a) * Real.Gamma (c - b) *
    Real.Gamma a * Real.Gamma b
  have hGamma₂c : Real.Gamma (2 - c) ≠ 0 := by
    intro h
    apply hK₂
    simp [gaussK₂, h]
  have hInv₁a : (Real.Gamma (1 - a))⁻¹ ≠ 0 := by
    intro h
    apply hK₂
    simp [gaussK₂, h]
  have hInv₁b : (Real.Gamma (1 - b))⁻¹ ≠ 0 := by
    intro h
    apply hK₂
    simp [gaussK₂, h]
  have hInvAc : (Real.Gamma (a - c + 1))⁻¹ ≠ 0 := by
    intro h
    apply hK₂
    simp [gaussK₂, h]
  have hInvBc : (Real.Gamma (b - c + 1))⁻¹ ≠ 0 := by
    intro h
    apply hK₂
    simp [gaussK₂, h]
  have hGamma₁a : Real.Gamma (1 - a) ≠ 0 := by
    intro h
    apply hInv₁a
    simp [h]
  have hGamma₁b : Real.Gamma (1 - b) ≠ 0 := by
    intro h
    apply hInv₁b
    simp [h]
  have hGammaBc : Real.Gamma (b - c + 1) ≠ 0 := by
    intro h
    apply hInvBc
    simp [h]
  by_cases hd : d = 0
  · have hFactor : Real.Gamma (c - a) = 0 ∨ Real.Gamma (c - b) = 0 ∨
        Real.Gamma a = 0 ∨ Real.Gamma b = 0 := by
      dsimp [d] at hd
      rcases mul_eq_zero.mp hd with h | h
      · grind
      · grind
    have hden : Real.Gamma (2 - c) ^ 2 * Real.Gamma (c - a) * Real.Gamma (c - b) *
        Real.Gamma a * Real.Gamma b = 0 := by
      grind
    conv_lhs => lhs; lhs; simp [gaussCoefficientRatio, hden]
    conv_lhs => rhs; equals 0 =>
      rcases hFactor with h | h | h | h <;>
        simp [gaussK₁, h]
    simp
  · have hGammaCa : Real.Gamma (c - a) ≠ 0 := by
      intro h
      apply hd
      simp [d, h]
    have hGammaCb : Real.Gamma (c - b) ≠ 0 := by
      intro h
      apply hd
      simp [d, h]
    have hGammaA : Real.Gamma a ≠ 0 := by
      intro h
      apply hd
      simp [d, h]
    have hGammaB : Real.Gamma b ≠ 0 := by
      intro h
      apply hd
      simp [d, h]
    dsimp [gaussCoefficientRatio, gaussK₁, gaussK₂]
    grind

/-! Pointwise Cramer reconstruction and holomorphy of the conjugate coefficients. -/

/-- The two Cramer coefficients reconstruct both the value and its first `∂z`
derivative from a nonvanishing analytic Wronskian pair. -/
theorem realGaussCramer_reconstruct
    (T : ℂ → ℝ) {f g : ℂ → ℂ} {z : ℂ}
    (hW : gaussCramerWronskian f g z ≠ 0) :
    T z = gaussCramerCoefficient₁ T f g z * f z +
        gaussCramerCoefficient₂ T f g z * g z ∧
      wirtingerZ (fun w => T w) z =
        gaussCramerCoefficient₁ T f g z * deriv f z +
          gaussCramerCoefficient₂ T f g z * deriv g z := by
  let A := gaussCramerNumerator₁ T g z
  let B := gaussCramerNumerator₂ T f z
  let W := gaussCramerWronskian f g z
  have hA : A * f z + B * g z = T z * W := by
    dsimp [A, B, W, gaussCramerNumerator₁, gaussCramerNumerator₂,
      gaussCramerWronskian]
    ring
  have hB : A * deriv f z + B * deriv g z =
      wirtingerZ (fun w => T w) z * W := by
    dsimp [A, B, W, gaussCramerNumerator₁, gaussCramerNumerator₂,
      gaussCramerWronskian]
    ring
  constructor
  · change T z = (A * W⁻¹) * f z + (B * W⁻¹) * g z
    trans (A * f z + B * g z) * W⁻¹
    · rw [hA]
      grind
    ring
  · change _ =
      (A * W⁻¹) * deriv f z + (B * W⁻¹) * deriv g z
    trans (A * deriv f z + B * deriv g z) * W⁻¹
    · rw [hB]
      grind
    ring

/-- The conjugates of the Cramer coefficients are holomorphic on the slit plane. -/
theorem realGaussCramer_conjugates_analytic
    (a b c : ℝ) (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f gaussCutPlane)
    (hg : AnalyticOnNhd ℂ g gaussCutPlane)
    (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0)
    (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0)
    (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    AnalyticOnNhd ℂ (fun z => star (gaussCramerCoefficient₁ T f g z)) gaussCutPlane ∧
      AnalyticOnNhd ℂ (fun z => star (gaussCramerCoefficient₂ T f g z)) gaussCutPlane := by
  have hcoeff := realGaussCramerCoefficients_wirtingerZ_eq_zero
    a b c T hT hf hg hODEf hODEg hW
  have hβdiff : DifferentiableOn ℂ
      (fun z => star (gaussCramerCoefficient₂ T f g z)) gaussCutPlane := by
    intro z hz
    obtain ⟨_, _, hβAt, hβz⟩ := hcoeff z hz
    exact (differentiableAt_star_of_wirtingerZ_eq_zero hβAt hβz).differentiableWithinAt
  refine ⟨DifferentiableOn.analyticOnNhd ?_ gaussCutPlane_isOpen,
    hβdiff.analyticOnNhd gaussCutPlane_isOpen⟩
  intro z hz
  obtain ⟨hαAt, hαz, _, _⟩ := hcoeff z hz
  exact (differentiableAt_star_of_wirtingerZ_eq_zero hαAt hαz).differentiableWithinAt

end DOZZ.Proofs

section

/-! The conjugate derivatives of a real solution are computed from its Cramer coefficients. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- The first conjugate Wirtinger derivative of a real Gauss solution is the corresponding
combination of conjugate derivatives of its Cramer coefficients. -/
theorem realGaussCramer_wirtingerBar_expansion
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
      wirtingerBar (fun w => T w) z =
        f z * wirtingerBar (gaussCramerCoefficient₁ T f g) z +
          g z * wirtingerBar (gaussCramerCoefficient₂ T f g) z := by
  intro z hz
  have hzReg := gaussCutPlane_subset_regularPlane hz
  have ht0 :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hT.1 z hzReg).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hzReg))).differentiableAt (by norm_num)
  obtain ⟨hαAt, _, hβAt, _⟩ := realGaussCramerCoefficients_wirtingerZ_eq_zero
    a b c T hT hf hg hODEf hODEg hW z hz
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  trans wirtingerBar (fun w => gaussCramerCoefficient₁ T f g w * f w +
    gaussCramerCoefficient₂ T f g w * g w) z
  · exact wirtingerBar_congr_of_eventuallyEq ht0 (by fun_prop) (by
      filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw
      exact (realGaussCramer_reconstruct T (hW w hw)).1)
  have h₁At : DifferentiableAt ℝ
      (fun w => gaussCramerCoefficient₁ T f g w * f w) z :=
    hαAt.mul (hfAt.restrictScalars ℝ)
  have h₂At : DifferentiableAt ℝ
      (fun w => gaussCramerCoefficient₂ T f g w * g w) z :=
    hβAt.mul (hgAt.restrictScalars ℝ)
  rw [wirtingerBar_add h₁At h₂At,
    wirtingerBar_mul hαAt (hfAt.restrictScalars ℝ),
    wirtingerBar_mul hβAt (hgAt.restrictScalars ℝ),
    wirtingerBar_eq_zero_of_differentiableAt hfAt,
    wirtingerBar_eq_zero_of_differentiableAt hgAt]
  ring

/-- After expanding the conjugated real PDE in a holomorphic fundamental pair, the two Cramer
coefficients' conjugate Gauss residuals have zero basis-weighted sum. -/
theorem realGaussCramer_conjugate_pde_expansion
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
      f z * (wirtingerBar (wirtingerBar
          (gaussCramerCoefficient₁ T f g)) z +
          star ((c - z * (a + b + 1)) / (z * (1 - z))) *
            wirtingerBar (gaussCramerCoefficient₁ T f g) z -
          star (a * b / (z * (1 - z))) *
            gaussCramerCoefficient₁ T f g z) +
        g z * (wirtingerBar (wirtingerBar
          (gaussCramerCoefficient₂ T f g)) z +
          star ((c - z * (a + b + 1)) / (z * (1 - z))) *
            wirtingerBar (gaussCramerCoefficient₂ T f g) z -
          star (a * b / (z * (1 - z))) *
            gaussCramerCoefficient₂ T f g z) = 0 := by
  /- The second conjugate Wirtinger derivative is likewise the basis-weighted sum of the second
conjugate derivatives of the coefficients. -/
  have realGaussCramer_wirtingerBar_second_expansion :
      ∀ z ∈ gaussCutPlane,
        wirtingerBar (wirtingerBar (fun u => (T u : ℂ))) z =
          f z * wirtingerBar (wirtingerBar
            (gaussCramerCoefficient₁ T f g)) z +
          g z * wirtingerBar (wirtingerBar
            (gaussCramerCoefficient₂ T f g)) z := by
    intro z hz
    have hzReg := gaussCutPlane_subset_regularPlane hz
    have hTAt := Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hT.1 z hzReg).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hzReg))
    let t0 : ℂ → ℂ := fun w => T w
    have hbarTfun : (wirtingerBar t0) =
        (fun w => star (wirtingerZ t0 w)) := by
      funext w
      unfold wirtingerBar
      conv_lhs => arg 1; arg 1; equals t0 =>
        funext w
        simp [t0]
    have hconjAnalytic := realGaussCramer_conjugates_analytic
      a b c T hT hf hg hODEf hODEg hW
    obtain ⟨hαAt, _, hβAt, _⟩ := realGaussCramerCoefficients_wirtingerZ_eq_zero
      a b c T hT hf hg hODEf hODEg hW z hz
    have hαBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
      gaussCutPlane_isOpen hconjAnalytic.1 hz
    have hβBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
      gaussCutPlane_isOpen hconjAnalytic.2 hz
    have hfAt := (hf z hz).differentiableAt
    have hgAt := (hg z hz).differentiableAt
    have hS₁At :=
      (hfAt.restrictScalars ℝ).mul hαBarAt
    have hS₂At :=
      (hgAt.restrictScalars ℝ).mul hβBarAt
    have hSbar : wirtingerBar (fun w =>
      f w * wirtingerBar (gaussCramerCoefficient₁ T f g) w +
        g w * wirtingerBar (gaussCramerCoefficient₂ T f g) w) z =
        f z * wirtingerBar (wirtingerBar
            (gaussCramerCoefficient₁ T f g)) z +
          g z * wirtingerBar (wirtingerBar
            (gaussCramerCoefficient₂ T f g)) z := by
      refine Eq.trans (wirtingerBar_add hS₁At hS₂At) ?_
      rw [wirtingerBar_mul (hfAt.restrictScalars ℝ) hαBarAt,
        wirtingerBar_mul (hgAt.restrictScalars ℝ) hβBarAt,
        wirtingerBar_eq_zero_of_differentiableAt hfAt,
        wirtingerBar_eq_zero_of_differentiableAt hgAt]
      ring
    exact Eq.trans (wirtingerBar_congr_of_eventuallyEq (hbarTfun ▸ (Complex.differentiable_conj.differentiableAt).comp z (differentiableAt_wirtingerZ_of_contDiffAt_two hTAt)) (hS₁At.add hS₂At) (by
      filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw
      exact realGaussCramer_wirtingerBar_expansion
        a b c T hT hf hg hODEf hODEg hW w hw)) hSbar
  intro z hz
  /- Conjugating the real Gauss PDE gives its conjugate-Wirtinger form. -/
  have hPDE :
      wirtingerBar (wirtingerBar (fun u => (T u : ℂ))) z +
        star ((c - z * (a + b + 1)) / (z * (1 - z))) *
          wirtingerBar (fun w => T w) z -
        star (a * b / (z * (1 - z))) * T z = 0 := by
    let t : ℂ → ℂ := fun w => T w
    have hself : (fun w => star (t w)) = t := by
      funext w
      simp [t]
    conv_lhs => lhs; lhs; equals star (wirtingerZ (wirtingerZ t) z) =>
      unfold wirtingerBar
      have hinner : (fun w => star (wirtingerBar t w)) = wirtingerZ t := by
        funext w
        simp only [wirtingerBar, star_star, hself]
      erw [hinner]
    unfold wirtingerBar
    rw [hself]
    simpa [t, hself] using congrArg star (hT.2 z (gaussCutPlane_subset_regularPlane hz))
  rw [realGaussCramer_wirtingerBar_second_expansion z hz, realGaussCramer_wirtingerBar_expansion
    a b c T hT hf hg hODEf hODEg hW z hz, (realGaussCramer_reconstruct T (hW z hz)).1] at hPDE
  linear_combination hPDE

end DOZZ.Proofs

end

section

/-! The conjugated PDE and its `∂z` derivative separate the two Cramer coefficients. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- The two Cramer coefficients of a real Gauss solution each satisfy the conjugated Gauss
equation. The proof differentiates their basis-weighted residual identity in the `∂z`
direction and uses the nonzero basis Wronskian. -/
theorem realGaussCramer_conjugate_residuals_eq_zero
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
      wirtingerBar (wirtingerBar
          (gaussCramerCoefficient₁ T f g)) z +
          star ((c - z * (a + b + 1)) / (z * (1 - z))) *
            wirtingerBar (gaussCramerCoefficient₁ T f g) z -
          star (a * b / (z * (1 - z))) *
            gaussCramerCoefficient₁ T f g z = 0 ∧
      wirtingerBar (wirtingerBar
          (gaussCramerCoefficient₂ T f g)) z +
          star ((c - z * (a + b + 1)) / (z * (1 - z))) *
            wirtingerBar (gaussCramerCoefficient₂ T f g) z -
          star (a * b / (z * (1 - z))) *
            gaussCramerCoefficient₂ T f g z = 0 := by
  intro z hz
  let α := gaussCramerCoefficient₁ T f g
  let β := gaussCramerCoefficient₂ T f g
  let p : ℂ → ℂ := fun w =>
    (c - w * (a + b + 1)) / (w * (1 - w))
  let q : ℂ → ℂ := fun w => a * b / (w * (1 - w))
  let R₁ : ℂ → ℂ := fun w =>
    wirtingerBar (wirtingerBar α) w +
      star (p w) * wirtingerBar α w - star (q w) * α w
  let R₂ : ℂ → ℂ := fun w =>
    wirtingerBar (wirtingerBar β) w +
      star (p w) * wirtingerBar β w - star (q w) * β w
  have hzReg := gaussCutPlane_subset_regularPlane hz
  have hden :=
    mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
  have hdenAt : DifferentiableAt ℂ (fun w => w * (1 - w)) z := by
    fun_prop
  have hpAt : DifferentiableAt ℂ p z := by
    have hmul : DifferentiableAt ℂ
        (· * ((a : ℂ) + b + 1)) z :=
      differentiableAt_id.mul (differentiableAt_const _)
    exact ((differentiableAt_const _).sub hmul).div hdenAt hden
  have hqAt : DifferentiableAt ℂ q z := by
    exact (differentiableAt_const ((a : ℂ) * b)).div hdenAt hden
  have hpStarAt : DifferentiableAt ℝ (fun w => star (p w)) z := by
    have hclm := Complex.differentiable_conj.differentiableAt (x := p z)
    exact hclm.comp z (hpAt.restrictScalars ℝ)
  have hqStarAt : DifferentiableAt ℝ (fun w => star (q w)) z := by
    exact (Complex.differentiable_conj.differentiableAt).comp z (hqAt.restrictScalars ℝ)
  obtain ⟨hαAt, hαz, hβAt, hβz⟩ := realGaussCramerCoefficients_wirtingerZ_eq_zero
    a b c T hT hf hg hODEf hODEg hW z hz
  have hconjAnalytic := realGaussCramer_conjugates_analytic
    a b c T hT hf hg hODEf hODEg hW
  have hαConj := hconjAnalytic.1
  have hβConj := hconjAnalytic.2
  have hαBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
    gaussCutPlane_isOpen hαConj hz
  have hβBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
    gaussCutPlane_isOpen hβConj hz
  have hαBarBarAt := differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate
    gaussCutPlane_isOpen hαConj hz
  have hβBarBarAt := differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate
    gaussCutPlane_isOpen hβConj hz
  have hαBarZ := wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate
    gaussCutPlane_isOpen hαConj hz
  have hβBarZ := wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate
    gaussCutPlane_isOpen hβConj hz
  have hαBarBarZ := wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate
    gaussCutPlane_isOpen hαConj hz
  have hβBarBarZ := wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate
    gaussCutPlane_isOpen hβConj hz
  have hpStarZ := wirtingerZ_star_eq_zero_of_differentiableAt hpAt
  have hqStarZ := wirtingerZ_star_eq_zero_of_differentiableAt hqAt
  have hR₁pAt : DifferentiableAt ℝ (fun w => star (p w) * wirtingerBar α w) z :=
    hpStarAt.mul hαBarAt
  have hR₁qAt : DifferentiableAt ℝ (fun w => star (q w) * α w) z :=
    hqStarAt.mul hαAt
  have hR₂pAt : DifferentiableAt ℝ (fun w => star (p w) * wirtingerBar β w) z :=
    hpStarAt.mul hβBarAt
  have hR₂qAt : DifferentiableAt ℝ (fun w => star (q w) * β w) z :=
    hqStarAt.mul hβAt
  have hR₁At : DifferentiableAt ℝ R₁ z := by
    dsimp [R₁]
    exact (hαBarBarAt.add hR₁pAt).sub hR₁qAt
  have hR₂At : DifferentiableAt ℝ R₂ z := by
    dsimp [R₂]
    exact (hβBarBarAt.add hR₂pAt).sub hR₂qAt
  have hR₁pZ : wirtingerZ (fun w => star (p w) * wirtingerBar α w) z = 0 := by
    rw [wirtingerZ_mul hpStarAt hαBarAt, hpStarZ, hαBarZ]
    simp
  have hR₁qZ : wirtingerZ (fun w => star (q w) * α w) z = 0 := by
    rw [wirtingerZ_mul hqStarAt hαAt, hqStarZ, hαz]
    simp
  have hR₂pZ : wirtingerZ (fun w => star (p w) * wirtingerBar β w) z = 0 := by
    rw [wirtingerZ_mul hpStarAt hβBarAt, hpStarZ, hβBarZ]
    simp
  have hR₂qZ : wirtingerZ (fun w => star (q w) * β w) z = 0 := by
    rw [wirtingerZ_mul hqStarAt hβAt, hqStarZ, hβz]
    simp
  have hR₁Z : wirtingerZ R₁ z = 0 := by
    dsimp [R₁]
    let A : ℂ → ℂ := wirtingerBar (fun u => wirtingerBar α u)
    let B : ℂ → ℂ := fun w => star (p w) * wirtingerBar α w
    let C : ℂ → ℂ := fun w => star (q w) * α w
    change wirtingerZ (fun w => A w + B w - C w) z = 0
    have hshape : (fun w => A w + B w - C w) = (fun w => (A + B) w - C w) := by
      funext w
      rfl
    rw [hshape, wirtingerZ_sub (hαBarBarAt.add hR₁pAt) hR₁qAt]
    change wirtingerZ (fun w => A w + B w) z - wirtingerZ C z = 0
    rw [wirtingerZ_add hαBarBarAt hR₁pAt]
    change wirtingerZ A z + wirtingerZ B z - wirtingerZ C z = 0
    change wirtingerZ B z = 0 at hR₁pZ
    rw [hR₁pZ]
    simp only [add_zero]
    change wirtingerZ A z = 0 at hαBarBarZ
    change wirtingerZ C z = 0 at hR₁qZ
    rw [hαBarBarZ, hR₁qZ]
    simp
  have hR₂Z : wirtingerZ R₂ z = 0 := by
    dsimp [R₂]
    let A : ℂ → ℂ := wirtingerBar (fun u => wirtingerBar β u)
    let B : ℂ → ℂ := fun w => star (p w) * wirtingerBar β w
    let C : ℂ → ℂ := fun w => star (q w) * β w
    change wirtingerZ (fun w => A w + B w - C w) z = 0
    have hshape : (fun w => A w + B w - C w) = (fun w => (A + B) w - C w) := by
      funext w
      rfl
    rw [hshape, wirtingerZ_sub (hβBarBarAt.add hR₂pAt) hR₂qAt]
    change wirtingerZ (fun w => A w + B w) z - wirtingerZ C z = 0
    rw [wirtingerZ_add hβBarBarAt hR₂pAt]
    change wirtingerZ A z + wirtingerZ B z - _ = 0
    change wirtingerZ B z = 0 at hR₂pZ
    simp [hR₂pZ, add_zero]
    change wirtingerZ A z = 0 at hβBarBarZ
    change wirtingerZ C z = 0 at hR₂qZ
    simp [hβBarBarZ, hR₂qZ]
  have hE := realGaussCramer_conjugate_pde_expansion
    a b c T hT hf hg hODEf hODEg hW z hz
  have hE0 : f z * R₁ z + g z * R₂ z = 0 := by
    assumption
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  let E : ℂ → ℂ := fun w => f w * R₁ w + g w * R₂ w
  have hEderiv : wirtingerZ E z = 0 := by
    rw [wirtingerZ_congr_of_eventuallyEq (by
      exact ((hfAt.restrictScalars ℝ).mul hR₁At).add
        ((hgAt.restrictScalars ℝ).mul hR₂At)) (differentiableAt_const (0 : ℂ)) (by
      filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw
      have h := realGaussCramer_conjugate_pde_expansion
        a b c T hT hf hg hODEf hODEg hW w hw
      simpa [E, R₁, R₂, α, β, p, q] using h)]
    simp [wirtingerZ]
  have hEderivSum :
      wirtingerZ (fun w => f w * R₁ w + g w * R₂ w) z = 0 := by
    assumption
  have hleftDeriv : wirtingerZ (fun w => f w * R₁ w) z = deriv f z * R₁ z := by
    rw [wirtingerZ_mul (hfAt.restrictScalars ℝ) hR₁At,
      hR₁Z, wirtingerZ_eq_deriv_of_differentiableAt hfAt]
    ring
  have hleftDerivFun : wirtingerZ (f * R₁) z = deriv f z * R₁ z := by
    exact hleftDeriv
  have hE1 : deriv f z * R₁ z + deriv g z * R₂ z = 0 := by
    change wirtingerZ (fun w => (f * R₁) w + (g * R₂) w) z = 0 at hEderivSum
    rw [wirtingerZ_add
      ((hfAt.restrictScalars ℝ).mul hR₁At)
      ((hgAt.restrictScalars ℝ).mul hR₂At)] at hEderivSum
    refine Eq.trans ?_ hEderivSum
    rw [hleftDerivFun]
    erw [wirtingerZ_mul (hgAt.restrictScalars ℝ) hR₂At,
      hR₂Z, wirtingerZ_eq_deriv_of_differentiableAt hgAt]
    ring
  have hR₁det : gaussCramerWronskian f g z * R₁ z = 0 := by
    dsimp [gaussCramerWronskian]
    linear_combination deriv g z * hE0 - g z * hE1
  have hR₂det : gaussCramerWronskian f g z * R₂ z = 0 := by
    dsimp [gaussCramerWronskian]
    linear_combination f z * hE1 - deriv f z * hE0
  grind

/-- Conjugating the Cramer coefficients gives two holomorphic solutions of the original Gauss
ODE on the slit plane. -/
theorem realGaussCramer_conjugates_solve_gauss
    (a b c : ℝ) (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f gaussCutPlane)
    (hg : AnalyticOnNhd ℂ g gaussCutPlane)
    (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0)
    (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0)
    (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    (∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c
        (fun w => star (gaussCramerCoefficient₁ T f g w)) z = 0) ∧
    (∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c
        (fun w => star (gaussCramerCoefficient₂ T f g w)) z = 0) := by
  have hconjAnalytic := realGaussCramer_conjugates_analytic
    a b c T hT hf hg hODEf hODEg hW
  have hres := realGaussCramer_conjugate_residuals_eq_zero
    a b c T hT hf hg hODEf hODEg hW
  constructor
  · intro z hz
    let α := gaussCramerCoefficient₁ T f g
    let A : ℂ → ℂ := fun w => star (α w)
    have hAanalytic := hconjAnalytic.1
    have hbar : wirtingerBar α z = star (deriv A z) := by
      exact wirtingerBar_eq_star_deriv_of_star_differentiableAt
        (hAanalytic z hz).differentiableAt (by rfl)
    have hbarbar : wirtingerBar (wirtingerBar α) z =
        star (deriv (deriv A) z) := by
      exact wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
        gaussCutPlane_isOpen hAanalytic hz
    have hbarStar : star (wirtingerBar α z) = deriv A z := by
      simp [hbar]
    have hbarbarStar : star (wirtingerBar (wirtingerBar α) z) =
        deriv (deriv A) z := by
      simp [hbarbar]
    have hnorm : deriv (deriv A) z +
        ((c - z * (a + b + 1)) / (z * (1 - z))) * deriv A z -
        (a * b / (z * (1 - z))) * A z = 0 := by
      have hc := congrArg star (hres z hz).1
      simp only [star_add, star_sub, star_mul, star_zero, star_star] at hc
      rw [hbarbarStar, hbarStar] at hc
      convert hc using 1
      ring
    have hden : z * (1 - z) ≠ 0 := by
      have hzReg := gaussCutPlane_subset_regularPlane hz
      exact mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
    let d := z * (1 - z)
    let m := c - z * (a + b + 1)
    let n := (a : ℂ) * b
    have hnorm' : deriv (deriv A) z + (m / d) * deriv A z -
        (n / d) * A z = 0 := by
      assumption
    have hm := mul_div_cancel₀ m hden
    have hn := mul_div_cancel₀ n hden
    have hmD : d * ((m / d) * deriv A z) = m * deriv A z := by
      grind
    have hdist : d * (deriv (deriv A) z + (m / d) * deriv A z -
        (n / d) * A z) =
        d * deriv (deriv A) z + m * deriv A z - n * A z := by
      grind
    have hnum : d * deriv (deriv A) z + m * deriv A z - n * A z = 0 := by
      refine Eq.trans hdist.symm ?_
      simp [hnorm']
    dsimp [gaussHolomorphicOperator]
    convert hnum using 1
    dsimp [d, m, n, A, α]
    ring_nf
  · intro z hz
    let β := gaussCramerCoefficient₂ T f g
    let B : ℂ → ℂ := fun w => star (β w)
    have hBanalytic := hconjAnalytic.2
    have hbar : wirtingerBar β z = star (deriv B z) := wirtingerBar_eq_star_deriv_of_star_differentiableAt
        (hBanalytic z hz).differentiableAt (by rfl)
    have hbarbar : wirtingerBar (wirtingerBar β) z =
        star (deriv (deriv B) z) := wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
        gaussCutPlane_isOpen hBanalytic hz
    have hbarStar : star (wirtingerBar β z) = deriv B z := by
      simp [hbar]
    have hnorm : deriv (deriv B) z +
        ((c - z * (a + b + 1)) / (z * (1 - z))) * deriv B z -
        (a * b / (z * (1 - z))) * B z = 0 := by
      have hc := congrArg star (hres z hz).2
      simp only [star_add, star_sub, star_mul, star_zero, star_star] at hc
      rw [show star (wirtingerBar (wirtingerBar β) z) =
          deriv (deriv B) z by
        simp [hbarbar],
        hbarStar] at hc
      convert hc using 1
      ring
    have hden : z * (1 - z) ≠ 0 := by
      have hzReg := gaussCutPlane_subset_regularPlane hz
      exact mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
    let d := z * (1 - z)
    let m := c - z * (a + b + 1)
    let n := (a : ℂ) * b
    have hm : d * (m / d) = m := mul_div_cancel₀ m hden
    have hdist : d * (deriv (deriv B) z + (m / d) * deriv B z -
        (n / d) * B z) =
        d * deriv (deriv B) z + m * deriv B z - n * B z := by
      grind
    have hnum : d * deriv (deriv B) z + m * deriv B z - n * B z = 0 := by
      refine Eq.trans hdist.symm ?_
      rw [show deriv (deriv B) z + (m / d) * deriv B z -
        (n / d) * B z = 0 by
        assumption]; simp
    dsimp [gaussHolomorphicOperator]
    convert hnum using 1
    dsimp [d, m, n, B, β]
    ring_nf

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-! Reality symmetrizes the constant tensor obtained from the Cramer coefficients. -/

/-- A real Gauss solution is a Hermitian tensor in any global analytic Gauss fundamental pair on
the slit plane. The constant coefficient matrix from the Cramer expansion is symmetrized using
the pointwise reality of the solution. -/
theorem realGaussCramer_hermitian_representation
    (a b c : ℝ) (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T)
    {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f gaussCutPlane)
    (hg : AnalyticOnNhd ℂ g gaussCutPlane)
    (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0)
    (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0)
    (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∃ α δ : ℝ, ∃ β : ℂ, ∀ z ∈ gaussCutPlane,
      T z =
        f z * star (α * f z + β * g z) +
          g z * star (star β * f z + δ * g z) := by
  /- Each conjugate Cramer coefficient has constant coordinates in any global analytic Gauss
fundamental pair on the slit plane. -/
  have realGaussCramer_conjugates_have_constant_basis_coordinates :
      ∃ u v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
        star (gaussCramerCoefficient₁ T f g z) = u.1 * f z + u.2 * g z ∧
        star (gaussCramerCoefficient₂ T f g z) = v.1 * f z + v.2 * g z := by
    have hconjAnalytic := realGaussCramer_conjugates_analytic
      a b c T hT hf hg hODEf hODEg hW
    have hconjODE := realGaussCramer_conjugates_solve_gauss
      a b c T hT hf hg hODEf hODEg hW
    obtain ⟨u, hu, _⟩ := gauss_two_solution_span_unique
      _ _ _ f g hf.differentiableOn hg.differentiableOn
      hODEf hODEg hW
      _
      hconjAnalytic.1.differentiableOn hconjODE.1
    obtain ⟨v, hv, _⟩ := gauss_two_solution_span_unique
      _ _ _ f g hf.differentiableOn hg.differentiableOn
      hODEf hODEg hW
      _
      hconjAnalytic.2.differentiableOn hconjODE.2
    refine ⟨u, v, ?_⟩
    intro z hz
    grind
  obtain ⟨u, v, hcoords⟩ := realGaussCramer_conjugates_have_constant_basis_coordinates
  let m₁₁ := star u.1
  let m₁₂ := star u.2
  let m₂₁ := star v.1
  let m₂₂ := star v.2
  let α := m₁₁.re
  let δ := m₂₂.re
  let β := (m₂₁ + star m₁₂) / 2
  have hβstar : star β = (m₁₂ + star m₂₁) / 2 := by
    simp [β, star_add]
    ring
  let Q : ℂ → ℂ → ℂ := fun x y =>
    m₁₁ * x * star x + m₁₂ * x * star y +
      m₂₁ * y * star x + m₂₂ * y * star y
  have hsymmetrize (x y : ℂ) :
      x * star (α * x + β * y) +
          y * star (star β * x + δ * y) =
        (Q x y + star (Q x y)) / 2 := by
    rw [show α = (m₁₁ + star m₁₁) / 2 by
      dsimp [α]
      rw [Complex.add_conj]
      norm_num, show δ = (m₂₂ + star m₂₂) / 2 by
      dsimp [δ]
      rw [Complex.add_conj]
      norm_num,
      hβstar]
    simp [Q, β, star_add, star_mul]
    ring_nf
  refine ⟨α, δ, β, ?_⟩
  intro z hz
  have hC₁ : gaussCramerCoefficient₁ T f g z =
      m₁₁ * star (f z) + m₁₂ * star (g z) := by
    trans star (star (gaussCramerCoefficient₁ T f g z))
    · simp
    refine Eq.trans (congrArg star (hcoords z hz).1) ?_
    rw [star_add, star_mul, star_mul]
    ring
  have hC₂ : gaussCramerCoefficient₂ T f g z =
      m₂₁ * star (f z) + m₂₂ * star (g z) := by
    trans star (star (gaussCramerCoefficient₂ T f g z))
    · simp
    refine Eq.trans (congrArg star (hcoords z hz).2) ?_
    rw [star_add, star_mul, star_mul]
    ring
  have hrec := (realGaussCramer_reconstruct T (hW z hz)).1
  have hTQ : T z = Q (f z) (g z) := by
    grind
  have hQreal : Q (f z) (g z) = star (Q (f z) (g z)) := by
    trans star (T z)
    · refine Eq.trans hTQ.symm ?_
      simp
    rw [hTQ]
  refine Eq.trans hTQ ?_
  refine Eq.trans ?_ (hsymmetrize _ _).symm
  grind

/-! The Cramer Hermitian representation specialized to the canonical zero basis. -/

/-! Matching values and first Wirtinger derivatives across the negative cut. -/

private def gaussNegativeCrossingCenter : ℂ := -1 / 2

private def gaussNegativeCrossingUpperSet : Set ℂ :=
  gaussNegativeCrossingDisk ∩ {z : ℂ | 0 < z.im}

private def gaussNegativeCrossingLowerSet : Set ℂ :=
  gaussNegativeCrossingDisk ∩ {z : ℂ | z.im < 0}

private theorem gaussNegativeCrossingUpperSet_isOpen :
    IsOpen gaussNegativeCrossingUpperSet := gaussNegativeCrossingDisk_isOpen.inter (isOpen_Ioi.preimage Complex.continuous_im)

private theorem gaussNegativeCrossingLowerSet_isOpen :
    IsOpen gaussNegativeCrossingLowerSet := gaussNegativeCrossingDisk_isOpen.inter (isOpen_Iio.preimage Complex.continuous_im)

private theorem gaussNegativeCrossingDisk_subset_regularPlane :
    gaussNegativeCrossingDisk ⊆ gaussRegularPlane := by
  intro z hz
  have hx := gaussNegativeCrossingDisk_real_bounds hz
  constructor
  · intro he
    have hre : z.re = 0 := by simp [he]
    linarith
  · intro he
    have hre : z.re = 1 := by simp [he]
    linarith

private theorem gaussNegativeCrossingSlitPlane_isOpen : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

private theorem gaussNegativeCrossingPhase_star
    (c : ℝ) :
    star (Complex.exp ((2 * Real.pi * Complex.I) * (1 - c))) =
      Complex.exp (-((2 * Real.pi * Complex.I) * (1 - c))) := by
  simp only [Complex.star_def, ← Complex.exp_conj]
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sub, map_one]

private theorem gaussNegativeCrossingUpper_closure :
    gaussNegativeCrossingCenter ∈ closure gaussNegativeCrossingUpperSet := by
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let r : ℝ := min (ε / 2) (1 / 8)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let w := gaussNegativeCrossingCenter + r * Complex.I
  refine ⟨w, hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖w - gaussNegativeCrossingCenter‖ = ‖r * Complex.I‖ := by simp [w]
      _ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
      _ < ε := hrε), ⟨?_, (by
    simp [w, gaussNegativeCrossingCenter, Complex.add_im, hr])⟩⟩
  change dist w gaussNegativeCrossingCenter < (1 / 4)
  rw [dist_eq_norm]
  calc
    ‖w - gaussNegativeCrossingCenter‖ = ‖r * Complex.I‖ := by simp [w]
    _ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
    _ < (1 / 4 : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by norm_num)

private theorem gaussNegativeCrossingLower_closure :
    gaussNegativeCrossingCenter ∈ closure
      (gaussNegativeCrossingDisk ∩ {z : ℂ | z.im < 0}) := by
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let r : ℝ := min (ε / 2) (1 / 8)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let w := gaussNegativeCrossingCenter - r * Complex.I
  refine ⟨w, hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖w - gaussNegativeCrossingCenter‖ = ‖-(r * Complex.I)‖ := by simp [w]
      _ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
      _ < ε := hrε), ⟨?_, (by
    simp [w, gaussNegativeCrossingCenter, Complex.sub_im, hr])⟩⟩
  change dist w gaussNegativeCrossingCenter < (1 / 4)
  rw [dist_eq_norm]
  calc
    ‖w - gaussNegativeCrossingCenter‖ = ‖-(r * Complex.I)‖ := by simp [w]
    _ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
    _ < (1 / 4 : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by norm_num)

private theorem crossing_functions_match_jets_of_eqOn
    {S : Set ℂ} {z : ℂ} (hS : IsOpen S) (hz : z ∈ closure S)
    {F G : ℂ → ℂ}
    (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z)
    (hFdiff : ∀ w ∈ S, DifferentiableAt ℝ F w)
    (hGdiff : ∀ w ∈ S, DifferentiableAt ℝ G w)
    (hEq : ∀ w ∈ S, F w = G w) :
    F z = G z ∧ wirtingerZ F z = wirtingerZ G z := by
  have hfreq := mem_closure_iff_frequently.mp hz
  have hderiv := tendsto_nhds_unique_of_frequently_eq
    (differentiableAt_wirtingerZ_of_contDiffAt_two hF).continuousAt.tendsto (differentiableAt_wirtingerZ_of_contDiffAt_two hG).continuousAt.tendsto (hfreq.mono fun w hw => by
      apply wirtingerZ_congr_of_eventuallyEq (hFdiff w hw) (hGdiff w hw)
      filter_upwards [hS.mem_nhds hw] with v hv
      exact hEq v hv)
  exact ⟨tendsto_nhds_unique_of_frequently_eq
    hF.continuousAt.tendsto hG.continuousAt.tendsto (hfreq.mono hEq), hderiv⟩

/-- The canonical Hermitian tensor of a real Gauss solution has no off-diagonal term. The
negative-cut crossing compares its two local representatives at the seam, including their value
and first `∂z` jet; a nonzero Wronskian then removes the off-diagonal entries. -/
theorem realGaussSolution_canonical_hermitian_offDiagonal_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (hc : ∀ n : ℤ, c ≠ n)
    (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T) :
    ∃ α δ : ℝ, ∃ β : ℂ,
      (∀ z ∈ gaussCutPlane,
        (T z : ℂ) =
          gaussFMinus H a b c z *
              star (α * gaussFMinus H a b c z +
                β * gaussFPlus H a b c z) +
            gaussFPlus H a b c z *
              star (star β * gaussFMinus H a b c z +
                δ * gaussFPlus H a b c z)) ∧
      β = 0 := by
  /- Every real Gauss solution has a Hermitian quadratic representation in the canonical zero basis
on the common cut plane. This is the direct input to the classification of real solutions, before
its monodromy constraints. -/
  have realGaussSolution_canonical_hermitian_representation :
      ∃ α δ : ℝ, ∃ β : ℂ, ∀ z ∈ gaussCutPlane,
        (T z : ℂ) =
          gaussFMinus H a b c z *
              star (α * gaussFMinus H a b c z +
                β * gaussFPlus H a b c z) +
            gaussFPlus H a b c z *
              star (star β * gaussFMinus H a b c z +
                δ * gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z) := by
    have hzero := gauss_local_basis_zero hH (a : ℂ) (b : ℂ) (c : ℂ) (by
      intro n hn
      apply hc n
      exact_mod_cast hn)
    refine realGaussCramer_hermitian_representation a b c T hT (hzero.1.analyticOnNhd gaussCutPlane_isOpen) (hzero.2.1.analyticOnNhd gaussCutPlane_isOpen)
      (by
        intro z hz
        exact (hzero.2.2.1 z hz).1) (by
        intro z hz
        exact (hzero.2.2.1 z hz).2.1) ?_
    intro z hz
    have hzreg := gaussCutPlane_subset_regularPlane hz
    have hw0 : 1 - z ≠ 0 := by
      intro he
      apply hzreg.2
      exact (sub_eq_zero.mp he).symm
    change gaussFMinus H a b c z *
        deriv (gaussFPlus H a b c) z -
      deriv (gaussFMinus H a b c) z *
        gaussFPlus H a b c z ≠ 0
    exact (hzero.2.2.1 z hz).2.2 ▸ mul_ne_zero (mul_ne_zero (by
      intro he
      apply hc 1
      exact_mod_cast (sub_eq_zero.mp he).symm) (Complex.cpow_ne_zero_iff.mpr (Or.inl hzreg.1))) (Complex.cpow_ne_zero_iff.mpr (Or.inl hw0))
  obtain ⟨α, δ, β, hrep⟩ :=
    realGaussSolution_canonical_hermitian_representation
  have hcC : ∀ n : ℤ, (c : ℂ) ≠ n := by
    intro n hn
    apply hc n
    exact_mod_cast hn
  have hchar := hH a b c (by
    intro n hn
    apply hcC (-n)
    exact hn.trans (by simp))
  let f : ℂ → ℂ := gaussFMinus H a b c
  let g : ℂ → ℂ := gaussNegativeCrossingSecond H a b c
  let F : ℂ → ℂ := fun z => T z
  have hf : AnalyticOnNhd ℂ f gaussNegativeCrossingDisk := by
    exact (hchar.1.analyticOnNhd gaussNegativeCrossingSlitPlane_isOpen).mono (by exact gaussNegativeCrossingDisk_subset_gaussSlitPlane)
  have hg : AnalyticOnNhd ℂ g gaussNegativeCrossingDisk := by
    simpa [g] using gaussNegativeCrossingSecond_analyticOnNhd hH
      a b _ hcC
  have hFcont : ∀ z ∈ gaussNegativeCrossingDisk, ContDiffAt ℝ 2 F z := by
    intro z hz
    have hzReg := gaussNegativeCrossingDisk_subset_regularPlane hz
    have hTAt := (hT.1 z hzReg).contDiffAt
      (gaussRegularPlane_isOpen.mem_nhds hzReg)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z hTAt
  let phase : ℂ :=
    Complex.exp ((2 * Real.pi * Complex.I) * (1 - c))
  have hphaseNe : phase ≠ 1 := by
    /- The local power `z^(1-c)` has nontrivial monodromy whenever `c` is nonintegral. -/
    have gaussZeroMonodromyPhase_ne_one : Complex.exp ((2 * Real.pi * Complex.I) * (1 - c : ℝ)) ≠ 1 := by
      apply realMonodromyPhase_ne_one_of_not_int
      intro n hn
      apply hc (1 - n)
      push_cast
      linarith
    simpa using gaussZeroMonodromyPhase_ne_one
  have hphaseUnit : star phase * phase = 1 := by
    rw [gaussNegativeCrossingPhase_star, ← Complex.exp_add]
    simp
  have hphase0 : phase ≠ 0 := Complex.exp_ne_zero _
  have hphaseStar : star phase = phase⁻¹ := eq_inv_of_mul_eq_one_left hphaseUnit
  have hphaseInvStar : star (phase⁻¹) = phase := by
    simp [hphaseStar]
  have hphaseInvUnit : phase⁻¹ * phase = 1 := inv_mul_cancel₀ hphase0
  have hphaseMulInvUnit : phase * phase⁻¹ = 1 := mul_inv_cancel₀ hphase0
  let Qup : ℂ → ℂ := hermitianQuadraticTensor f g
    α (star β) β δ
  let Bdown : ℂ := star β * phase
  let Cdown : ℂ := β * phase⁻¹
  let Qdown : ℂ → ℂ := hermitianQuadraticTensor f g
    α Bdown Cdown δ
  have hQupAt : ∀ z ∈ gaussNegativeCrossingDisk, ContDiffAt ℝ 2 Qup z := by
    intro z hz
    exact hermitianQuadraticTensor_contDiffAt_two hf hg
      α _ β δ hz
  have hQdownAt : ∀ z ∈ gaussNegativeCrossingDisk, ContDiffAt ℝ 2 Qdown z := by
    intro z hz
    exact hermitianQuadraticTensor_contDiffAt_two hf hg
      α Bdown Cdown δ hz
  have hUpperEq : ∀ z ∈ gaussNegativeCrossingUpperSet, F z = Qup z := by
    intro z hz
    have hrepz := hrep z (Or.inl (ne_of_gt hz.2))
    change F z = _ at hrepz
    refine Eq.trans hrepz ?_
    dsimp [F, Qup, f, g, hermitianQuadraticTensor]
    rw [show gaussNegativeCrossingSecond H (a : ℂ) (b : ℂ) (c : ℂ) z = gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z by
        simp [gaussNegativeCrossingSecond, gaussFPlus, ← complexCpow_eq_exp_log_neg_phase_upper hz.2]]
    simp only [map_add, map_mul, Complex.conj_conj,
      Complex.conj_ofReal]
    ring_nf
  have hLowerEq : ∀ z ∈ gaussNegativeCrossingLowerSet, F z = Qdown z := by
    intro z hz
    have hrepz := hrep z (Or.inl (ne_of_lt hz.2))
    /- Below the cut, the local second basis differs from the principal one by the full monodromy
phase `exp(2πi(1-c))`. -/
    have htrans :
        gaussNegativeCrossingSecond H a b c z =
          Complex.exp ((2 * Real.pi * Complex.I) * (1 - c)) *
              gaussFPlus H a b c z := by
      simp only [gaussNegativeCrossingSecond, gaussFPlus,
        complexCpow_eq_exp_log_neg_phase_lower hz.2]
      trans Complex.exp (Complex.log (-z) * (1 - c)) *
        (Complex.exp ((2 * Real.pi * Complex.I) * (1 - c)) *
          Complex.exp (-Real.pi * Complex.I * (1 - c))) *
        H (a - c + 1) (b - c + 1) (2 - c) z
      · conv_rhs => arg 1; arg 2; equals Complex.exp (Real.pi * Complex.I * (1 - c)) =>
          rw [← Complex.exp_add]
          congr 1
          ring
      refine Eq.trans ?_ rfl
      ring
    have hplus : gaussFPlus H a b c z =
        phase⁻¹ * g z := by
      grind
    change F z = _ at hrepz
    refine Eq.trans hrepz ?_
    dsimp [F, Qdown, Bdown, Cdown, f, g, hermitianQuadraticTensor]
    simp only [hplus, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (phase⁻¹) = phase from hphaseInvStar]
    linear_combination ((δ : ℂ) * g z * (starRingEnd ℂ) (g z)) * hphaseMulInvUnit
  have hUpperFdiff : ∀ z ∈ gaussNegativeCrossingUpperSet,
      DifferentiableAt ℝ F z := by
    intro z hz
    exact (hFcont z hz.1).differentiableAt (by norm_num)
  have hLowerFdiff : ∀ z ∈ gaussNegativeCrossingLowerSet,
      DifferentiableAt ℝ F z := by
    intro z hz
    exact (hFcont z hz.1).differentiableAt (by norm_num)
  have hUpperQdiff : ∀ z ∈ gaussNegativeCrossingUpperSet,
      DifferentiableAt ℝ Qup z := by
    intro z hz
    exact (hQupAt z hz.1).differentiableAt (by norm_num)
  have hLowerQdiff : ∀ z ∈ gaussNegativeCrossingLowerSet,
      DifferentiableAt ℝ Qdown z := by
    intro z hz
    exact (hQdownAt z hz.1).differentiableAt (by norm_num)
  have hcenter : gaussNegativeCrossingCenter ∈ gaussNegativeCrossingDisk := by
    norm_num [gaussNegativeCrossingDisk, gaussNegativeCrossingCenter,
      Metric.mem_ball, dist_eq_norm]
  have hcenterC2 : ContDiffAt ℝ 2 F gaussNegativeCrossingCenter := hFcont _ hcenter
  have hcenterUpC2 : ContDiffAt ℝ 2 Qup gaussNegativeCrossingCenter := hQupAt _ hcenter
  have hcenterDownC2 : ContDiffAt ℝ 2 Qdown gaussNegativeCrossingCenter := hQdownAt _ hcenter
  have hJetsUp := crossing_functions_match_jets_of_eqOn
    gaussNegativeCrossingUpperSet_isOpen gaussNegativeCrossingUpper_closure
    hcenterC2 hcenterUpC2 hUpperFdiff hUpperQdiff hUpperEq
  have hJetsDown := crossing_functions_match_jets_of_eqOn
    gaussNegativeCrossingLowerSet_isOpen gaussNegativeCrossingLower_closure
    hcenterC2 hcenterDownC2 hLowerFdiff hLowerQdiff hLowerEq
  have hW : f gaussNegativeCrossingCenter * deriv g gaussNegativeCrossingCenter -
      deriv f gaussNegativeCrossingCenter * g gaussNegativeCrossingCenter ≠ 0 := by
    have h := gaussNegativeCrossing_wronskian_ne_zero hH
      a b _ hcC gaussNegativeCrossingCenter hcenter
    simpa [gaussCramerWronskian, f, g] using h
  have hβHerm : Cdown - β = star (Bdown - star β) := by
    simp only [Bdown, Cdown, star_sub, star_mul, star_star, hphaseStar]
    ring
  have h₀ : (Bdown - star β) * f gaussNegativeCrossingCenter *
        star (g gaussNegativeCrossingCenter) +
      (Cdown - β) * g gaussNegativeCrossingCenter *
        star (f gaussNegativeCrossingCenter) = 0 := by
    have hvalue := hJetsDown.1.symm.trans hJetsUp.1
    change α * f gaussNegativeCrossingCenter * star (f gaussNegativeCrossingCenter) +
        Bdown * f gaussNegativeCrossingCenter * star (g gaussNegativeCrossingCenter) +
        Cdown * g gaussNegativeCrossingCenter * star (f gaussNegativeCrossingCenter) +
        δ * g gaussNegativeCrossingCenter * star (g gaussNegativeCrossingCenter) =
      α * f gaussNegativeCrossingCenter * star (f gaussNegativeCrossingCenter) +
        star β * f gaussNegativeCrossingCenter * star (g gaussNegativeCrossingCenter) +
        β * g gaussNegativeCrossingCenter * star (f gaussNegativeCrossingCenter) +
        δ * g gaussNegativeCrossingCenter * star (g gaussNegativeCrossingCenter) at hvalue
    linear_combination hvalue
  have h₁ : (Bdown - star β) * deriv f gaussNegativeCrossingCenter *
        star (g gaussNegativeCrossingCenter) +
      (Cdown - β) * deriv g gaussNegativeCrossingCenter *
        star (f gaussNegativeCrossingCenter) = 0 := by
    have hderiv := hJetsDown.2.symm.trans hJetsUp.2
    rw [hermitianQuadraticTensor_wirtingerZ hf hg α Bdown Cdown δ hcenter,
      hermitianQuadraticTensor_wirtingerZ hf hg (α : ℂ) (star β) β (δ : ℂ) hcenter] at hderiv
    change α * deriv f gaussNegativeCrossingCenter *
        star (f gaussNegativeCrossingCenter) +
        Bdown * deriv f gaussNegativeCrossingCenter * star (g gaussNegativeCrossingCenter) +
        Cdown * deriv g gaussNegativeCrossingCenter * star (f gaussNegativeCrossingCenter) +
        δ * deriv g gaussNegativeCrossingCenter *
          star (g gaussNegativeCrossingCenter) =
      α * deriv f gaussNegativeCrossingCenter *
        star (f gaussNegativeCrossingCenter) +
        star β * deriv f gaussNegativeCrossingCenter * star (g gaussNegativeCrossingCenter) +
        β * deriv g gaussNegativeCrossingCenter * star (f gaussNegativeCrossingCenter) +
        δ * deriv g gaussNegativeCrossingCenter *
          star (g gaussNegativeCrossingCenter) at hderiv
    linear_combination hderiv
  have hOffDiag := hermitianOffDiagonal_eq_zero_of_value_and_z_derivative
    _ _
    _ _
    _ _ hW hβHerm h₀ h₁
  have hCzero : Cdown - β = 0 := hOffDiag.2
  have hphaseInvNe : phase⁻¹ ≠ 1 := by
    intro h
    apply hphaseNe
    simpa using congrArg Inv.inv h
  have hβfactor : β * (phase⁻¹ - 1) = 0 := by
    dsimp [Cdown] at hCzero
    linear_combination hCzero
  have hβzero : β = 0 := by
    rcases mul_eq_zero.mp hβfactor with hβ | hphase
    · exact hβ
    · grind
  exact ⟨α, δ, β, hrep, hβzero⟩

/-! Physical parameter inequalities and Gamma coefficient positivity. -/

/-- The strict four-point Seiberg range gives the ordered, nonresonant physical Gauss parameters.
-/
theorem _root_.DOZZ.gauss_physical_parameter_range (γ χ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hχ : χ = γ / 2 ∨ χ = 2 / γ)
    (hsum : 2 * Q γ + χ < α₁ + α₂ + α₃)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    0 < gaussParameterA γ χ α₁ α₂ α₃ ∧
      gaussParameterA γ χ α₁ α₂ α₃ < gaussParameterB γ χ α₁ α₂ α₃ ∧
      gaussParameterB γ χ α₁ α₂ α₃ < gaussParameterC γ χ α₁ ∧
      gaussParameterC γ χ α₁ < 1 ∧
      0 < gaussParameterC γ χ α₁ - gaussParameterA γ χ α₁ α₂ α₃ -
        gaussParameterB γ χ α₁ α₂ α₃ ∧
      gaussParameterC γ χ α₁ - gaussParameterA γ χ α₁ α₂ α₃ -
        gaussParameterB γ χ α₁ α₂ α₃ < 1 ∧
      0 < gaussK₁ (gaussParameterA γ χ α₁ α₂ α₃)
        (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) ∧
      0 < gaussK₂ (gaussParameterA γ χ α₁ α₂ α₃)
        (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) := by
  let A := gaussParameterA γ χ α₁ α₂ α₃
  let B := gaussParameterB γ χ α₁ α₂ α₃
  let C := gaussParameterC γ χ α₁
  have hhalf_lt_one : γ / 2 < 1 := by linarith
  have hχpos : 0 < χ := by
    rcases hχ with hχ | hχ
    · linarith
    · rw [hχ]
      positivity
  have hχQ : χ * Q γ = χ ^ 2 + 1 := by
    rcases hχ with hχ | hχ
    · rw [hχ]
      unfold Q
      field_simp
      ring
    · rw [hχ]
      unfold Q
      field_simp
  have hχQsub : χ * (Q γ - χ) = 1 := by linear_combination hχQ
  have hα₁χ : χ < α₁ := by linarith
  have hα₂χ : χ < α₂ := by linarith
  have hAbase : χ / 2 * (Q γ - χ) - 1 / 2 = 0 := by linear_combination hχQ / 2
  have hA : 0 < A := by
    rw [show A = χ / 2 * (α₁ + α₂ + α₃ - Q γ - 2 * χ) - 1 / 2 by
      dsimp [A, gaussParameterA]
      ring]
    refine lt_of_eq_of_lt hAbase.symm ?_
    apply sub_lt_sub_right
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hAB : A < B := by
    rw [← sub_pos]
    convert mul_pos hχpos (sub_pos.mpr hα₃) using 1
    dsimp [A, B, gaussParameterA, gaussParameterB]
    linear_combination (-1) * hχQ
  have hδeq : C - A - B = χ * (Q γ - α₂) := by
    dsimp [A, B, C, gaussParameterA, gaussParameterB, gaussParameterC]
    linear_combination (-1) * hχQ
  have hδpos := hδeq ▸ mul_pos hχpos (sub_pos.mpr hα₂)
  have hC1 : C < 1 := by
    dsimp [C, gaussParameterC]
    have hQ₁ := sub_pos.mpr hα₁
    linarith only [mul_pos hχpos hQ₁]
  have hBC : B < C := by linarith
  have hCpos : 0 < C := by linarith
  have hCApos : 0 < C - A := by linarith
  have hCBpos : 0 < C - B := by linarith
  refine ⟨hA, hAB, hBC, hC1, hδpos, ?_, ?_, ?_⟩
  · rw [hδeq]
    refine lt_of_lt_of_eq ?_ hχQsub
    gcongr
  · unfold gaussK₁
    have hgC := Real.Gamma_pos_of_pos hCpos
    have hgCA := Real.Gamma_pos_of_pos hCApos
    have hgCB := Real.Gamma_pos_of_pos hCBpos
    have hgA := Real.Gamma_pos_of_pos hA
    have hgB := Real.Gamma_pos_of_pos (lt_trans hA hAB)
    positivity
  · unfold gaussK₂
    have hg2C := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - C)
    have hg1A := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - A)
    have hg1B := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - B)
    have hgA1 := Real.Gamma_pos_of_pos (by linarith : 0 < A - C + 1)
    have hgB1 := Real.Gamma_pos_of_pos (by linarith : 0 < B - C + 1)
    positivity

end DOZZ.Proofs
