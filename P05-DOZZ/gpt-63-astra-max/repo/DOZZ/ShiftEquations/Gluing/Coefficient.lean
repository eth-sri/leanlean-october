/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ClassificationCutCrossingBranch
public import DOZZ.ShiftEquations.Quotient.RemovablePeriodic
public import Mathlib.Analysis.Meromorphic.Complex

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter _root_.Set Topology

/-!
# Meromorphic germs for the gluing identities

The shift coefficient `z ↦ 𝒜(χ, z, α₂, α₃)` is meromorphic on `ℂ`; real translations and the
reflection `z ↦ c - z` preserve horizontal strips and meromorphy. Identities between such germs
that hold frequently near one point of a strip hold near every point of it.
-/

/-- **The shift coefficient is meromorphic in its first charge.** -/
theorem meromorphic_shiftCoeffA (γ : ℝ) (χ α₂ α₃ : ℂ) :
    Meromorphic (shiftCoeffA γ χ · α₂ α₃) := by
  intro x
  unfold shiftCoeffA
  exact ((((MeromorphicAt.const _ _).mul (meromorphicAt_lFun_comp (f := fun z : ℂ => χ * z) (z := x) (by fun_prop))).mul (meromorphicAt_lFun_comp (f := fun z : ℂ => χ * z - χ ^ 2) (z := x) (by fun_prop))).mul (meromorphicAt_lFun_comp
    (by fun_prop))).div (((meromorphicAt_lFun_comp
    (f := fun z => χ / 2 * ((z + α₂ + α₃) - χ - 2 * Q γ)) (by fun_prop)).mul (meromorphicAt_lFun_comp
    (by fun_prop))).mul (meromorphicAt_lFun_comp
    (by fun_prop)))

/-- Real translations preserve horizontal strips. -/
theorem add_ofReal_mem_horizontalStrip_glue {h : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip h) (t : ℝ) :
    z + t ∈ horizontalStrip h := by
  have hz' : |z.im| < h := hz
  change _ < h
  simpa using hz'

/-- Meromorphy is preserved by a real translation of the variable. -/
theorem MeromorphicOn.comp_add_ofReal {f : ℂ → ℂ} {h : ℝ} (hf : MeromorphicOn f (horizontalStrip h))
    (t : ℝ) : MeromorphicOn (fun z => f (z + t)) (horizontalStrip h) := fun z hz =>
  (hf _ (add_ofReal_mem_horizontalStrip_glue hz t)).comp_analyticAt (g := (· + (t : ℂ)))
    (by fun_prop)

/-- Meromorphy is preserved by a reflection of the variable across a real point. -/
theorem MeromorphicOn.comp_ofReal_sub {f : ℂ → ℂ} {h : ℝ} (hf : MeromorphicOn f (horizontalStrip h))
    (t : ℝ) : MeromorphicOn (fun z => f (t - z)) (horizontalStrip h) := fun z hz =>
  (hf _ (by
      have hz' : |z.im| < h := hz
      change _ < h
      simpa using hz')).comp_analyticAt
    (by fun_prop)

/-- Horizontal strips are preconnected. -/
theorem isPreconnected_horizontalStrip (h : ℝ) : IsPreconnected (horizontalStrip h) := by
  have hconv : Convex ℝ (horizontalStrip h) := by
    intro x hx y hy a b ha hb hab
    change |(a • x + b • y).im| < h
    have hx' : |x.im| < h := hx
    have hy' : |y.im| < h := hy
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine lt_of_lt_of_eq (b := a * h + b * h) ?_ ?_
    · rcases ha.lt_or_eq with ha' | ha'
      · nlinarith
      · subst ha'
        simp only [zero_add, zero_mul] at hab ⊢
        rw [hab]
        linarith
    grind
  exact hconv.isPreconnected

end DOZZ.Proofs

section

/-!
# The diagonal Gauss coefficient ratio as a shift coefficient

On the diagonal `Q = χ + 1/χ` the Gauss parameters `a`, `b`, `c` of the physical hypergeometric
family satisfy, with `Σ = z + α₂ + α₃`,
`c = χ z - χ²`, `a = χ/2 (Σ - χ - 2 Q)`, `b = χ/2 (Σ - 2 α₃ - χ)`,
`a - c + 1 = χ/2 (Σ - 2 z - χ)`, `c - b = χ/2 (Σ - 2 α₂ - χ)` and `2 - c = 2 + χ² - χ z`.

Consequently `shiftCoeffA` is `l(-χ²) l(χ z) l(c)` times the Gamma quotient `X / Y` (with
`X = Γ(1-a) Γ(1-b) Γ(a-c+1) Γ(b-c+1)` and `Y = Γ(c-a) Γ(c-b) Γ(a) Γ(b)`), while
`gaussCoefficientRatio` is `-(Γ(c) / Γ(2-c))²` times the same quotient. The scalar identity
`-(Γ(c) / Γ(2-c))² l(2-c) = l(c)` for `c ≠ 1` glues the two. All Gamma identities are proved over
`ℝ` and cast to `ℂ` once.
-/

namespace DOZZ.Proofs

/-- The real-variable `l` function `Γ(x) / Γ(1 - x)` (literal quotient, no nonvanishing
hypotheses). -/
def gaussRatio_l (x : ℝ) : ℝ := Real.Gamma x / Real.Gamma (1 - x)

/-! ### Parameter identities on the diagonal `Q = χ + 1/χ` -/

section Parameters

variable {γ χ z α₂ α₃ : ℝ}

/-- `c = χ z - χ²`. -/
theorem gaussRatio_param_c (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    gaussParameterC γ χ z = χ * z - χ ^ 2 := by
  unfold gaussParameterC
  rw [hQ]
  field_simp
  ring

/-- `a = χ/2 · (Σ - χ - 2 Q)`. -/
theorem gaussRatio_param_a (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    gaussParameterA γ χ z α₂ α₃ = χ / 2 * ((z + α₂ + α₃) - χ - 2 * Q γ) := by
  unfold gaussParameterA
  rw [hQ]
  field_simp
  ring

/-- `b = χ/2 · (Σ - 2 α₃ - χ)`. -/
theorem gaussRatio_param_b (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    gaussParameterB γ χ z α₂ α₃ = χ / 2 * ((z + α₂ + α₃) - 2 * α₃ - χ) := by
  unfold gaussParameterB
  rw [hQ]
  field_simp
  ring

/-- `a - c + 1 = χ/2 · (Σ - 2 z - χ)`. -/
theorem gaussRatio_param_a_sub_c (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    gaussParameterA γ χ z α₂ α₃ - gaussParameterC γ χ z + 1 =
      χ / 2 * ((z + α₂ + α₃) - 2 * z - χ) := by
  unfold gaussParameterA gaussParameterC
  rw [hQ]
  field_simp
  ring

/-- `c - b = χ/2 · (Σ - 2 α₂ - χ)`. -/
theorem gaussRatio_param_c_sub_b (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    gaussParameterC γ χ z - gaussParameterB γ χ z α₂ α₃ =
      χ / 2 * ((z + α₂ + α₃) - 2 * α₂ - χ) := by
  unfold gaussParameterB gaussParameterC
  rw [hQ]
  field_simp
  ring

/-- `2 - c = 2 + χ² - χ z`. -/
theorem gaussRatio_param_two_sub_c (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    2 - gaussParameterC γ χ z = 2 + χ ^ 2 - χ * z := by
  rw [gaussRatio_param_c hχ hQ]
  ring

end Parameters

/-! ### The real Gamma identities -/

/-- Unfolding `l (a - c + 1)`. -/
theorem gaussRatio_l_sub_add_one (a c : ℝ) :
    gaussRatio_l (a - c + 1) = Real.Gamma (a - c + 1) / Real.Gamma (c - a) := by
  unfold gaussRatio_l
  ring

/-- Unfolding `l (c - b)`. -/
theorem gaussRatio_l_sub (b c : ℝ) :
    gaussRatio_l (c - b) = Real.Gamma (c - b) / Real.Gamma (b - c + 1) := by
  unfold gaussRatio_l
  ring

/-- The key scalar identity `-(Γ(c) / Γ(2-c))² · l(2-c) = l(c)` for `c ≠ 1`. -/
theorem gaussRatio_key {c : ℝ} (hc : c ≠ 1) :
    -(Real.Gamma c / Real.Gamma (2 - c)) ^ 2 * gaussRatio_l (2 - c) = gaussRatio_l c := by
  conv_lhs => rhs; equals Real.Gamma (2 - c) / Real.Gamma (c - 1) =>
    unfold gaussRatio_l
    conv_lhs => arg 2; arg 1; equals c - 1 => ring
  unfold gaussRatio_l
  rw [show Real.Gamma c = (c - 1) * Real.Gamma (c - 1) by
    have := Real.Gamma_add_one (sub_ne_zero.mpr hc)
    rwa [sub_add_cancel] at this, show Real.Gamma (2 - c) = (1 - c) * Real.Gamma (1 - c) by
    have := Real.Gamma_add_one (sub_ne_zero.mpr hc.symm)
    rwa [show 1 - c + 1 = 2 - c by ring] at this]
  grind

/-- The real form of the identity: for `c ≠ 1` and arbitrary real factors `L₁, L₂`. -/
theorem gaussRatio_real_identity {a b c : ℝ} (hc : c ≠ 1) (L₁ L₂ : ℝ) :
    gaussCoefficientRatio a b c * (L₁ * L₂ * gaussRatio_l (2 - c)) =
      L₁ * L₂ * gaussRatio_l c * gaussRatio_l (a - c + 1) /
        (gaussRatio_l a * gaussRatio_l b * gaussRatio_l (c - b)) := by
  rw [← gaussRatio_key hc, gaussRatio_l_sub_add_one, gaussRatio_l_sub b c]
  unfold gaussCoefficientRatio
  generalize gaussRatio_l (2 - c) = T
  unfold gaussRatio_l
  grind

/-! ### Passage to `ℂ` -/

/-- `lFun` at a real point is the cast of the real `l` function. -/
theorem gaussRatio_lFun_ofReal (x : ℝ) : lFun x = gaussRatio_l x := by
  unfold lFun gaussRatio_l
  rw [show 1 - x = ((1 - x : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal]
  push_cast
  rfl

/-- `lFun` at a complex number equal to a real cast. -/
theorem gaussRatio_lFun_of_eq {x : ℂ} {r : ℝ} (h : x = r) :
    lFun x = gaussRatio_l r := by
  exact h ▸ gaussRatio_lFun_ofReal r

/-- **The diagonal Gauss coefficient ratio is the shift coefficient** divided by the three
`l`-factors of the corresponding reflection shift, whenever `Q = χ + 1/χ` and `c ≠ 1`. -/
theorem gaussCoefficientRatio_mul_eq_shiftCoeffA {γ χ z α₂ α₃ : ℝ} (hχ : χ ≠ 0)
    (hQ : Q γ = χ + 1 / χ) (hc : gaussParameterC γ χ z ≠ 1) :
    (gaussCoefficientRatio (gaussParameterA γ χ z α₂ α₃) (gaussParameterB γ χ z α₂ α₃)
        (gaussParameterC γ χ z) : ℂ) *
      (lFun (-(χ : ℂ) ^ 2) * lFun ((χ : ℂ) * z) * lFun (2 + (χ : ℂ) ^ 2 - (χ : ℂ) * z)) =
      shiftCoeffA γ χ z α₂ α₃ := by
  have hreal := gaussRatio_real_identity (a := gaussParameterA γ χ z α₂ α₃)
    (b := gaussParameterB γ χ z α₂ α₃) hc (gaussRatio_l (-χ ^ 2)) (gaussRatio_l (χ * z))
  have e1 : lFun (-χ ^ 2) = gaussRatio_l (-χ ^ 2) :=
    gaussRatio_lFun_of_eq (by push_cast; ring)
  have e2 : lFun (χ * z) = gaussRatio_l (χ * z) :=
    gaussRatio_lFun_of_eq (by push_cast; ring)
  have e3 : lFun (2 + χ ^ 2 - χ * z) =
      gaussRatio_l (2 - gaussParameterC γ χ z) :=
    gaussRatio_lFun_of_eq (by rw [gaussRatio_param_two_sub_c hχ hQ]; push_cast; ring)
  have e4 : lFun (χ * z - χ ^ 2) = gaussRatio_l (gaussParameterC γ χ z) :=
    gaussRatio_lFun_of_eq (by rw [gaussRatio_param_c hχ hQ]; push_cast; ring)
  have e5 : lFun (χ / 2 * ((z + α₂ + α₃) - 2 * z - χ)) =
      gaussRatio_l (gaussParameterA γ χ z α₂ α₃ - gaussParameterC γ χ z + 1) :=
    gaussRatio_lFun_of_eq (by rw [gaussRatio_param_a_sub_c hχ hQ]; push_cast; ring)
  have e6 : lFun (χ / 2 * ((z + α₂ + α₃) - χ - 2 * Q γ)) =
      gaussRatio_l (gaussParameterA γ χ z α₂ α₃) :=
    gaussRatio_lFun_of_eq (by rw [gaussRatio_param_a hχ hQ]; push_cast; ring)
  have e7 : lFun (χ / 2 * ((z + α₂ + α₃) - 2 * α₃ - χ)) =
      gaussRatio_l (gaussParameterB γ χ z α₂ α₃) :=
    gaussRatio_lFun_of_eq (by rw [gaussRatio_param_b hχ hQ]; push_cast; ring)
  have e8 : lFun (χ / 2 * ((z + α₂ + α₃) - 2 * α₂ - χ)) =
      gaussRatio_l (gaussParameterC γ χ z - gaussParameterB γ χ z α₂ α₃) :=
    gaussRatio_lFun_of_eq (by rw [gaussRatio_param_c_sub_b hχ hQ]; push_cast; ring)
  unfold shiftCoeffA
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact_mod_cast hreal

/-- The instance `χ = γ/2` of `gaussCoefficientRatio_mul_eq_shiftCoeffA`. -/
theorem gaussCoefficientRatio_mul_eq_shiftCoeffA_half {γ z α₂ α₃ : ℝ} (hγ : 0 < γ)
    (hc : gaussParameterC γ (γ / 2) z ≠ 1) :
    (gaussCoefficientRatio (gaussParameterA γ (γ / 2) z α₂ α₃)
        (gaussParameterB γ (γ / 2) z α₂ α₃) (gaussParameterC γ (γ / 2) z) : ℂ) *
      (lFun (-((γ / 2 : ℝ) : ℂ) ^ 2) * lFun (((γ / 2 : ℝ) : ℂ) * z) *
        lFun (2 + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * z)) =
      shiftCoeffA γ (γ / 2 : ℝ) z α₂ α₃ := by
  refine gaussCoefficientRatio_mul_eq_shiftCoeffA (by positivity) ?_ hc
  unfold Q
  field_simp
  ring

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# Uniqueness of diagonal Gauss representations

A real function on the principal cut plane has at most one representation
`A |F₋|² + D |F₊|²` in the Gauss basis at zero, provided the denominator parameter `c` avoids the
integers. The proof views the representation as a constant Hermitian tensor in the two holomorphic
functions `F₋` and `F₊`, and applies the coefficient-recovery theorem for such tensors at the
midpoint `1/2`, where the explicit Wronskian of the zero basis does not vanish.

## Main results

* `DOZZ.Proofs.diagonal_gauss_coefficients_unique`: the diagonal coefficients `A` and `D` are
  determined by the function they represent.
-/

/-- The product of a complex number and its conjugate is the cast of its squared norm. -/
private theorem diagUnique_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- A Hermitian tensor with real diagonal coefficients and zero off-diagonal coefficients is the
cast of the real combination of the squared norms of the two holomorphic factors. -/
private theorem diagUnique_tensor_eq_ofReal (f g : ℂ → ℂ) (A D : ℝ) (z : ℂ) :
    hermitianQuadraticTensor f g A 0 0 D z =
      (A * ‖f z‖ ^ 2 + D * ‖g z‖ ^ 2 : ℝ) := by
  simp only [hermitianQuadraticTensor, zero_mul, add_zero]
  trans A * (f z * star (f z)) + D * (g z * star (g z))
  · ring
  rw [diagUnique_mul_star_eq_norm_sq, diagUnique_mul_star_eq_norm_sq]
  push_cast
  ring

/-- The Wronskian of the zero basis does not vanish at the midpoint `1/2` of the cut plane when the
denominator parameter avoids the integers. -/
theorem diagUnique_wronskian_ne_zero {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    gaussFMinus H a b c (1 / 2) * deriv (gaussFPlus H a b c) (1 / 2) -
      deriv (gaussFMinus H a b c) (1 / 2) * gaussFPlus H a b c (1 / 2) ≠ 0 := by
  exact gaussFPlus_wronskian_identity hH a b c hc (1 / 2 : ℂ) (by norm_num [gaussCutPlane]) ▸ mul_ne_zero (mul_ne_zero (by
    intro he
    apply hc 1
    rw [Int.cast_one]
    exact (sub_eq_zero.mp he).symm) (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))

/-- **Uniqueness of diagonal Gauss representations.** If a real function on the cut plane has two
representations `A |F₋|² + D |F₊|²` in the Gauss basis at zero with `c ∉ ℤ`, the coefficients
agree. -/
theorem diagonal_gauss_coefficients_unique {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) {a b c : ℝ} (hc : ∀ n : ℤ, (c : ℂ) ≠ (n : ℂ))
    {T : ℂ → ℝ} {A₁ D₁ A₂ D₂ : ℝ}
    (h₁ : ∀ z ∈ gaussCutPlane, T z =
      A₁ * ‖gaussFMinus H a b c z‖ ^ 2 + D₁ * ‖gaussFPlus H a b c z‖ ^ 2)
    (h₂ : ∀ z ∈ gaussCutPlane, T z =
      A₂ * ‖gaussFMinus H a b c z‖ ^ 2 + D₂ * ‖gaussFPlus H a b c z‖ ^ 2) :
    A₁ = A₂ ∧ D₁ = D₂ := by
  have hcoeff := hermitianTensor_coefficients_eq_of_eqOn gaussCutPlane_isOpen ((gaussFMinus_differentiableOn_cutPlane hH (a : ℂ) (b : ℂ) _ hc).analyticOnNhd
    gaussCutPlane_isOpen) ((gaussFPlus_differentiableOn_cutPlane hH (a : ℂ) (b : ℂ) _ hc).analyticOnNhd
    gaussCutPlane_isOpen)
    _ 0 0 (D₁ : ℂ) (A₂ : ℂ) 0 0 (D₂ : ℂ) (by norm_num [gaussCutPlane])
    (diagUnique_wronskian_ne_zero hH (a : ℂ) (b : ℂ) (c : ℂ) hc) (by
      intro z hz
      rw [diagUnique_tensor_eq_ofReal, diagUnique_tensor_eq_ofReal, ← h₁ z hz, ← h₂ z hz])
  exact ⟨Complex.ofReal_injective hcoeff.1, Complex.ofReal_injective hcoeff.2.2.2⟩

/-!
# The reflected coefficient from two diagonal representations

At charges where both the normalized classification
(`DOZZ.degenerateFourPoint_diagonal_classification`) and a diagonal formula with a second
coefficient `K` hold on the cut plane, uniqueness of diagonal Gauss representations identifies
`K = C(α₁ - χ, α₂, α₃) ρ(a, b, c)`, with `ρ` the Gauss coefficient ratio.
-/

/-- `c ∉ ℤ` for `0 < c < 1`. -/
theorem complex_ne_int_of_mem_unit {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∀ n : ℤ, (c : ℂ) ≠ n := by
  intro n hn
  have hcn : c = n := by exact_mod_cast hn
  have h0' : 0 < n := by exact_mod_cast (hcn ▸ h0)
  have h1' : n < 1 := by exact_mod_cast (hcn ▸ h1)
  omega

/-- **The second diagonal coefficient is fixed by the classification.** -/
theorem second_coefficient_of_classification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (γ μ χ α₁ α₂ α₃ K : ℝ)
    (hc : ∀ n : ℤ, (gaussParameterC γ χ α₁ : ℂ) ≠ n)
    (h22 : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
            (gaussParameterC γ χ α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
              (gaussParameterC γ χ α₁) *
            ‖gaussFPlus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
              (gaussParameterC γ χ α₁) z‖ ^ 2))
    (hform : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
          ‖gaussFMinus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
            (gaussParameterC γ χ α₁) z‖ ^ 2 +
        K * ‖gaussFPlus H (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
            (gaussParameterC γ χ α₁) z‖ ^ 2) :
    K = gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
        (gaussParameterC γ χ α₁) * structureConstant P M γ μ (α₁ - χ) α₂ α₃ := by
  have h := diagonal_gauss_coefficients_unique hH hc (T := fourPointT P M γ μ (-χ) α₁ α₂ α₃)
    (A₁ := structureConstant P M γ μ (α₁ - χ) α₂ α₃) (A₂ := structureConstant P M γ μ (α₁ - χ) α₂ α₃)
    (D₁ := K) (D₂ := structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
      gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃) (gaussParameterB γ χ α₁ α₂ α₃)
        (gaussParameterC γ χ α₁)) hform (fun z hz => by grind)
  rw [h.2]
  ring

/-!
# The reflected γ/2 shift at a real charge: algebra and parameter windows

The reflected shift at a real `α₁` near `Q` combines three identities: the coefficient identity
`R(α₁) C(2Q - α₁ - γ/2) = ρ C(α₁ - γ/2)` from the two diagonal representations
(`DOZZ.degenerateFourPoint_diagonal_classification`, `DOZZ.gammaHalf_reflected_formula`), the first
reflection shift `R(α₁) D = -μπ R(α₁ + γ/2)` (`DOZZ.reflectionR_first_shift_meromorphic`), and
`ρ D = 𝒜` (the Gamma identity). Eliminating `R(α₁)` and `ρ` gives
`R(α₁ + γ/2) C(2Q - α₁ - γ/2) = -𝒜 C(α₁ - γ/2)/(πμ)`.
-/

/-- **The reflected shift, as pure algebra.** -/
theorem reflected_shift_algebra {Rz Rz2 C₁ C₂ ρ D A μπ : ℂ} (hμπ : μπ ≠ 0) (hD : D ≠ 0)
    (hshift : Rz = -μπ * Rz2 / D) (hcoef : Rz * C₁ = ρ * C₂) (hρ : ρ * D = A) :
    Rz2 * C₁ = -(1 / μπ) * A * C₂ := by
  grind

end DOZZ.Proofs
