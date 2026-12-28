module

public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.FourPoint.Diagonal.Assembly
import DOZZ.FourPoint.Reflected.Normalization
import DOZZ.Hypergeom.GaussConnectionMinus
import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.ShiftEquations.Shift.RbarShift
public import DOZZ.ShiftEquations.Shift.ShiftGluing
public import DOZZ.ShiftEquations.DualR.Limits
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.TwoPole.Expansion
import Mathlib.Analysis.Meromorphic.Complex
public import DOZZ.ShiftEquations.Shift.Continuation3
public import DOZZ.ShiftEquations.DualR.DualL
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
universe u

namespace DOZZ.Proofs

variable {Ω : Type*} {x : ℂ} {γ : ℝ} [MeasurableSpace Ω] {P : Measure Ω} {r μ : ℝ}
  (h1 : ∀ m : ℕ, x ≠ -m) (a : ℝ) (hμ : 0 < μ) {c : ℝ} (hγ : 0 < γ) (b : ℝ) {α : ℝ} {G : ℂ → ℂ}
  (h2 : ∀ m : ℕ, 1 - x ≠ -m) (hγ2 : γ < 2) {w : ℂ}

/-- Swapping the last two finite roots also swaps their charges. -/
theorem seeds_mass_swap_last (κ : ℝ) (ν : Measure ℂ) :
    coulombMass γ ν ![κ, a, b] ![w, 1, 0] c =
      coulombMass γ ν ![κ, b, a] ![w, 0, 1] c := by
  unfold coulombMass
  apply lintegral_congr
  intro x
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one]
  ring

include hγ hγ2 in
/-- **Crossing symmetry at the dual charge.** The reduced four-point function with degenerate
charge `-2/γ` is symmetric under `z ↦ 1 - z` with the charges at zero and one exchanged,
throughout its carrier. -/
theorem dual_fourPoint_reflection {X : Ω → Distr} {M : Ω → Measure ℂ} (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (z : ℂ) :
    fourPointT P M γ μ (-(2 / γ)) a b c z =
      fourPointT P M γ μ (-(2 / γ)) b a c (1 - z) := by
  have hm := coulombMass_affine_moment_inf hγ ![-(2 / γ), a, b] hX hγ2 hM c ![z, 0, 1] (-1) 1 (by norm_num)
  rw [show (fun k : Fin 3 => (-1 : ℂ) * (![z, 0, 1] : Fin 3 → ℂ) k + 1) =
      ![1 - z, 1, 0] by
      funext k
      fin_cases k
      · change _ * z + 1 = 1 - z
        ring
      · simp
      simp, show infSExp .. = fourPointSExp γ (-(2 / γ)) a b c by
      unfold infSExp fourPointSExp
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero]
      ring] at hm
  simp only [norm_neg, norm_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hm
  simp_rw [seeds_mass_swap_last] at hm
  have hs : fourPointSExp γ (-(2 / γ)) b a c = fourPointSExp γ (-(2 / γ)) a b c := by
    unfold fourPointSExp
    ring
  unfold fourPointT
  grind

/-- The width of the near-`Q` window in which the dual fusion applies with `η = 2(Q - α₁)` and
`ξ = 1/2`. -/
def dualSeedWindow (γ : ℝ) : ℝ := (4 - γ ^ 2) * γ / 64

/-- A Gauss parameter strictly between two consecutive integers is not an integer. -/
theorem seeds_ne_int_of_mem_Ioo (h0 : 0 < c) (h1 : c < 1) :
    ∀ n : ℤ, (c : ℂ) ≠ n := by
  intro n hn
  have hn' : c = n := by exact_mod_cast hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast  hn' ▸ h0 
  have hn1 : n < (1 : ℤ) := by exact_mod_cast  hn' ▸ h1 
  omega

/-- **The dual reflection identity near `Q`.** For `α₁` within `dualSeedWindow γ` of `Q`, the second
diagonal coefficient of the classified dual four-point function is the reflection coefficient times
the reflected structure constant, for every witness of `R(α₁)`. The input `hFusion` is the complete
statement of `dual_full_fusion_and_asymptotic` at universe `u`. -/
theorem dual_reflection_identity_near_Q
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ < Q γ) (hnear : Q γ - α₁ < dualSeedWindow γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsReflectionData P γ α₁ B Z)
    (hFusion : ∀ {Ω : Type u} [MeasurableSpace Ω]
      {H : ℂ → ℂ → ℂ → ℂ → ℂ}
      (_hH : IsGaussHypergeometricFamily H)
      P M X
      γ μ α₁ α₂ α₃ η ξ
      (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
      (_hη : 0 < η) (_hη₂ : η < γ / 2) (_hξ : 0 < ξ) (_hξ₂ : ξ < 1)
      (_hαlo : Q γ - η < α₁) (_hαhi : α₁ < Q γ)
      (_hα₂ : α₂ < Q γ) (_hα₃ : α₃ < Q γ)
      (_hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
      (_hslack₁ :  4 / γ  * (Q γ - α₁) < ξ)
      (_hslack₂ :  4 / γ  * (Q γ - α₁) <
        (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
      (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
          let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
          let c := gaussParameterC γ (2 / γ) α₁
          let κ :=  4 / γ  * (Q γ - α₁)
          (∃ r : ℂ → ℝ,
            (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                     ‖z‖ ^ κ  + r z) ∧
              Tendsto (fun z => r z / ‖z‖ ^ κ)
                (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0)) ∧
             ∀ z ∈ gaussCutPlane,
              fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
                structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFMinus H a b c z‖ ^ 2 +
                  reflectionR P γ μ α₁ (B α₁) Z *
                    structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                      ‖gaussFPlus H a b c z‖ ^ 2 ) :
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
          (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  obtain ⟨hη0, hη1, hηlo, hslack₁, hslack₂⟩ :=  show 0 < 2 * (Q γ - α₁) ∧ 2 * (Q γ - α₁) < γ / 2 ∧ Q γ - 2 * (Q γ - α₁) < α₁ ∧  4 / γ  * (Q γ - α₁) < 1 / 2 ∧  4 / γ  * (Q γ - α₁) < (1 - 1 / 2) * (4 - γ * α₁ - 2 * γ * (2 * (Q γ - α₁))) by
      set d := Q γ - α₁ with hd_def
      have hdw : d < (4 - _) * γ / 64 := hnear
      have hd16 : d < γ / 16 := by
        nlinarith
      have hγQ : γ * Q γ = γ ^ 2 / 2 + 2 := by
        unfold Q
        grind
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_lt_iff₀ hγ]
        linarith
      · have hcore : 4 * (Q γ - α₁) < (2 - γ ^ 2 / 2 - 3 * γ * (Q γ - α₁)) / 2 * γ := by nlinarith
        rw [show (1 - 1 / 2) * (4 - γ * α₁ - 2 * γ * (2 * d)) =
            (2 - γ ^ 2 / 2 - 3 * γ * d) / 2 by grind, div_mul_eq_mul_div, div_lt_iff₀ hγ]
        linarith 
  obtain ⟨B', Z', -, hB', hrest⟩ := hFusion hH P M X γ μ α₁ α₂ α₃ _ _
    hγ hγ2 hμ hη0 hη1 (by norm_num) (by norm_num) hηlo hα₁ hα₂ hα₃ hs hslack₁ hslack₂ hX hM
  obtain ⟨-, -, -, -, hC0, hC1, -⟩ :=
    dual_seed_parameter_intervals α₁ α₂ α₃ hγ2 hγ hα₁ hα₂ hα₃ hs
  rw [(diagonal_gauss_coefficients_unique (T :=  fourPointT P M γ μ _ α₁ α₂ α₃ ) (A₁ := structureConstant P M γ μ _ α₂ α₃) (D₁ := structureConstant P M γ μ _ α₂ α₃ *
gaussCoefficientRatio _
_ _) (A₂ := structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃) (D₂ := reflectionR P γ μ α₁ (B' α₁) Z' *
structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃) hH _ (seeds_ne_int_of_mem_Ioo hC0 hC1)  fun z hz => by
rw [degenerateFourPoint_diagonal_classification hH hγ hγ2 hμ (Or.inr rfl) hα₁ hα₂ hα₃ hs hX hM z hz]
ring  fun z hz => by
grind).2, reflectionR_eq_of_isReflectionData hB μ hB']

/-- The complexified reflection exponent `p(z) = 2(Q - z)/γ`. -/
def reflectionExponentC (γ : ℝ) (z : ℂ) : ℂ := 2 * ((Q γ : ℂ) - z) / γ

/-- The full coefficient built from a unit-volume coefficient `G`. -/
def reflectionRFromBar (γ μ : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (μ : ℂ) ^ reflectionExponentC γ z * Complex.Gamma (-reflectionExponentC γ z) *
    reflectionExponentC γ z * G z

theorem reflectionExponentC_ofReal :
    reflectionExponentC γ α =  reflectionExponent γ α  := by
  unfold reflectionExponentC reflectionExponent
  simp

include hμ

/-- **The full coefficient at a real charge.** -/
theorem reflectionRFromBar_ofReal {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hG : G α =  reflectionBarR P γ α B Z ) :
    reflectionRFromBar γ μ G α =  reflectionR P γ μ α B Z  := by
  simp_all [reflectionRFromBar, reflectionR, reflectionExponentC_ofReal, ← Complex.ofReal_cpow hμ.le, ← Complex.ofReal_neg, Complex.Gamma_ofReal]

/-- **The full coefficient is meromorphic where the unit-volume one is.** -/
theorem meromorphicOn_reflectionRFromBar {U : Set ℂ} (hG : MeromorphicOn G U) : MeromorphicOn (reflectionRFromBar γ μ G) U := by
  intro z hz
  have hp : AnalyticAt ℂ (reflectionExponentC γ) z := by
    unfold reflectionExponentC
    fun_prop
  have hpow : AnalyticAt ℂ (fun w => (μ : ℂ) ^ reflectionExponentC γ w) z := by
    have hd : Differentiable ℂ (fun w => (μ : ℂ) ^ reflectionExponentC γ w) := fun w =>
      (show DifferentiableAt ℂ .. by
        unfold reflectionExponentC
        fun_prop).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hμ.ne'))
    exact hd.analyticAt z
  exact ((hpow.meromorphicAt.mul ((Meromorphic.Gamma _).comp_analyticAt  hp.neg)).mul hp.meromorphicAt).mul (hG z hz)

include hγ

/-- **The unit-volume shift gives the full shift**, off `p(z) = -1`. -/
theorem reflectionRFromBar_shift (hrel : G (w - (γ / 2 : ℝ)) = rbarShiftMultiplier γ w * G w) (hp : reflectionExponentC γ w + 1 ≠ 0) :
    reflectionRFromBar γ μ G (w - γ / 2) =
      -(μ * Real.pi) * reflectionRFromBar γ μ G w /
        (lFun (- γ ^ 2  / 4) * lFun (γ * w / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * w / 2)) := by
  have hw : w - γ / 2 = w - (γ / 2 : ℝ) := by simp
  unfold reflectionRFromBar
  rw [hw, hrel, ← hw, show ∀ (z : ℂ), reflectionExponentC γ (z - γ / 2) = reflectionExponentC γ z + 1 by
      intro z
      unfold reflectionExponentC
      have hγ0  := Complex.ofReal_ne_zero.mpr hγ.ne'
      grind, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hμ.ne'),
    Complex.cpow_one, show Complex.Gamma (-reflectionExponentC ..) =
       -(reflectionExponentC .. + 1)  * Complex.Gamma (-(reflectionExponentC .. + 1)) by
      rw [← Complex.Gamma_add_one _ (neg_ne_zero.mpr hp)]
      ring_nf]
  unfold rbarShiftMultiplier
  grind [reflectionExponentC]

omit hγ hμ

/-- `l` is nonzero on `(1, 2)`. -/
theorem lR_ne_zero_of_mem_one_two {v : ℝ} (h1 : 1 < v) (h2 : v < 2) : lR v ≠ 0 :=
  div_ne_zero (by positivity)
    (Real.Gamma_ne_zero (real_ne_neg_nat_of_frac (k := -1) (by grind)
      (by grind)))

include hγ hγ2 in
/-- The shift multiplier is analytic and nonzero at a real point of `(γ, Q)`. -/
theorem rbarShiftMultiplier_analyticAt_ne_zero :
    ∃ z₀ , AnalyticAt ℂ (rbarShiftMultiplier γ) z₀ ∧ rbarShiftMultiplier γ z₀ ≠ 0 := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  set a₁ : ℝ := (γ + Q γ) / 2 with ha₁
  have hγQ : γ < Q γ := by linarith
  have ha₁1 : γ < a₁ := by linarith
  have ha₁2 : a₁ < Q γ := by linarith
  have hopen : IsOpen {z : ℂ | γ < z.re ∧ z.re < Q γ} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  refine ⟨a₁, (show DifferentiableOn ℂ (rbarShiftMultiplier γ) {z | γ < z.re ∧ z.re < Q γ} by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      rw [funext (show ∀ (z : ℂ), rbarShiftMultiplier γ z = 2 * ( Q γ  - z) / γ * Real.pi * (lFun (- γ ^ 2  / 4))⁻¹ * (Complex.Gamma (1 - (γ * z / 2 - γ ^ 2 / 4)) * (Complex.Gamma (γ * z / 2 - γ ^ 2 / 4))⁻¹) * (Complex.Gamma (1 - (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * z / 2)) * (Complex.Gamma (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * z / 2))⁻¹) by
          grind [rbarShiftMultiplier, lFun_inv])]
      have hu : DifferentiableAt ℂ (fun w : ℂ => (γ : ℂ) * w / 2 - (γ : ℂ) ^ 2 / 4) z := by
        fun_prop
      have hv : DifferentiableAt ℂ (fun w : ℂ => 2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * w / 2) z := by
        fun_prop
      exact ((((differentiableAt_const _).sub differentiableAt_id).const_mul _ |>.div_const _
        |>.mul_const _).mul (differentiableAt_const _)).mul
          ((differentiableAt_Gamma_comp (by fun_prop) (by
          simp [pow_two]
          have : _ < γ * _ := mul_lt_mul_of_pos_left hz.2 hγ
          have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by grind
          nlinarith)).mul
            (differentiableAt_inv_Gamma_comp hu)) |>.mul
          (((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_mem_neg (by
          simp [pow_two]
          have : _ < γ * z.re := mul_lt_mul_of_pos_left hz.1 hγ
          nlinarith) (by
          simp [pow_two]
          have : _ < γ * _ := mul_lt_mul_of_pos_left hz.2 hγ
          have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by grind
          nlinarith))).comp z
            (by fun_prop)).mul (differentiableAt_inv_Gamma_comp hv))).analyticAt
    (hopen.mem_nhds ⟨by assumption, by assumption⟩),
    ?_⟩
  rw [rbarShiftMultiplier_ofReal, Complex.ofReal_ne_zero]
  have hγQ' : γ * Q γ = 2 + γ ^ 2 / 2 := by grind
  have hu1  := mul_lt_mul_of_pos_left ha₁1 hγ
  have hu2  := mul_lt_mul_of_pos_left ha₁2 hγ
  exact div_ne_zero (by positivity) (mul_ne_zero (mul_ne_zero (lR_ne_zero_of_mem_neg (by nlinarith) (by nlinarith)) (lR_ne_zero_of_mem_unit (by nlinarith) (by nlinarith))) (lR_ne_zero_of_mem_one_two (by nlinarith) (by nlinarith)))

/-- Off one point, eventually in every punctured neighborhood. -/
theorem eventually_ne_nhdsNE_any (c : ℂ) : ∀ᶠ w in 𝓝[≠] x, w ≠ c := by
  by_cases hxc : x = c
  · subst hxc
    exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (eventually_ne_nhds hxc)

/-- The physical reflection domain. -/
def reflectionDomain : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1}

include h1 h2

/-- `l` is continuous and nonzero at points `x` with `x` and `1 - x` off the Gamma poles. -/
theorem continuousAt_lFun :
    ContinuousAt lFun x := (Complex.differentiableAt_Gamma x h1).continuousAt.div ((Complex.differentiableAt_Gamma _ h2).continuousAt.comp
                                                                                     (by fun_prop)) (Complex.Gamma_ne_zero h2)

theorem lFun_ne_zero :
    lFun x ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero h1) (Complex.Gamma_ne_zero h2)

omit h1 h2

/-- A real point strictly between two consecutive integers is off every pole. -/
theorem ofReal_ne_neg_nat_of_mem (h :  -1 < r ∧ r < 0  ∨  0 < r ∧ r < 1  ∨
     1 < r ∧ r < 2 ) : ∀ m : ℕ, (r : ℂ) ≠ -m := by
  intro m hm
  have hr : r = -m := by exact_mod_cast hm
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp_all
  · grind
  grind

/-- The `l`-arguments of the coefficient at real points of the domain. -/
theorem lFun_arguments_mem (hq : (γ, α) ∈ reflectionDomain) :
    (-1 < γ / 2 * α - γ ^ 2 / 4 - 1 ∧ γ / 2 * α - γ ^ 2 / 4 - 1 < 0) ∧
      (0 < 1 + γ / 2 * (α - Q γ) ∧ 1 + γ / 2 * (α - Q γ) < 1) ∧
      (-1 < - γ ^ 2  / 4 ∧ - γ ^ 2  / 4 < 0) ∧  0 < γ ^ 2 / 4 ∧ γ ^ 2 / 4 < 1  := by
  obtain ⟨hγ, hγ2, hα1, hα2⟩ := hq
  have hQ : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by
    rw [Q]
    grind
  have hγsq : γ ^ 2 < 4 := by
    nlinarith
  have h1  := mul_lt_mul_of_pos_left hα1 (by positivity)
  have h2  := mul_lt_mul_of_pos_left hα2 (by positivity)
  grind [pow_pos]

/-- Composition of `l` with a continuous map through an admissible real value. -/
theorem continuousAt_lFun_comp {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hf : ContinuousAt f q) (hr : f q = r) (hr1 :  -1 < r ∧ r < 0  ∨  0 < r ∧ r < 1 ) :
    ContinuousAt (fun p => lFun (f p)) q ∧ lFun (f q) ≠ 0 := by
  have h1 : ∀ m : ℕ, f q ≠ -m := by
    grind [ofReal_ne_neg_nat_of_mem]
  have h2 : ∀ m : ℕ, 1 - f q ≠ -m := by
    rw [hr, show (1 : ℂ) - r = (1 - r : ℝ) by simp]
    refine ofReal_ne_neg_nat_of_mem ?_
    grind
  exact ⟨(continuousAt_lFun h1 h2).comp hf, lFun_ne_zero h1 h2⟩

/-- **The `formulaforbarR` coefficient is continuous on the physical domain.** -/
theorem continuousOn_rbarCoefficient :
    ContinuousOn (fun q  => rbarCoefficient q.1 q.2) reflectionDomain := by
  intro q hq
  apply ContinuousAt.continuousWithinAt
  obtain ⟨ha, hb, hc, hd⟩ := lFun_arguments_mem hq
  have hγ0  := hq.1.ne'
  have hc1 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  have cA := continuousAt_lFun_comp (f := fun p : ℝ × ℝ =>
      (p.1 : ℂ) / 2 * (p.2 : ℂ) - (p.1 : ℂ) ^ 2 / 4 - 1)
    ((((hc1.div_const 2).mul (Complex.continuous_ofReal.comp continuous_snd)).sub ((hc1.pow 2).div_const 4)).sub continuous_const).continuousAt
    (r := q.1 / 2 * q.2 - q.1 ^ 2 / 4 - 1) (by push_cast; ring) (Or.inl ha)
  have cB := continuousAt_lFun_comp (f := fun p : ℝ × ℝ =>
      1 + (p.1 : ℂ) / 2 * ((p.2 : ℂ) - (Q p.1 : ℂ))) (continuousAt_const.add ((Complex.continuous_ofReal.comp continuous_fst).continuousAt
                                                  |>.div_const _ |>.mul ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.sub
                                                  (Complex.continuous_ofReal.continuousAt.comp (by
                                                    unfold Q
                                                    fun_prop)))))
    (r := 1 + q.1 / 2 * (q.2 - Q q.1)) (by simp) (Or.inr hb)
  have cC := continuousAt_lFun_comp (f := fun p : ℝ × ℝ => - (p.1 : ℂ) ^ 2  / 4)
    ((hc1.pow 2).neg.div_const 4).continuousAt
    (r := - q.1 ^ 2  / 4) (by push_cast; ring) (Or.inl hc)
  have cD := continuousAt_lFun_comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) ^ 2 / 4)
    ((hc1.pow 2).div_const 4).continuousAt
    (r := q.1 ^ 2 / 4) (by push_cast; ring) (Or.inr hd)
  exact ((continuousAt_const.div (Complex.continuous_ofReal.comp continuous_fst).continuousAt
            (Complex.ofReal_ne_zero.mpr hγ0)).mul cA.1).div ((cB.1.mul cC.1).mul cD.1) (mul_ne_zero (mul_ne_zero cB.2 cC.2) cD.2)

end DOZZ.Proofs
