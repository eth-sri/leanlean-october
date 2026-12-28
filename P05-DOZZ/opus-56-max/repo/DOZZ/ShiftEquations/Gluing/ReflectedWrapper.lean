module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.ShiftEquations.Reflection.RbarContinuity
import DOZZ.Hypergeom.GaussConnectionMinus
import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.Complex.Basic
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.ReflectedEnd.Formula

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- **The reflected shift, as pure algebra.** -/
theorem reflected_shift_algebra {Rz Rz2 C₁ C₂ ρ D A μπ : ℂ} (hμπ : μπ ≠ 0) (hD : D ≠ 0)
    (hshift : Rz = -μπ * Rz2 / D) (hcoef : Rz * C₁ = ρ * C₂) (hρ : ρ * D = A) :
    Rz2 * C₁ = -(1 / μπ) * A * C₂ := by
  grind

/-- On the near-`Q` window, the Gauss parameter `c` of the γ/2 formulas lies in `(0, 1)`. -/
theorem gaussParameterC_half_mem {γ α₁ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (h1 : Q γ - γ / 16 < α₁) (h2 : α₁ < Q γ) :
    0 < gaussParameterC γ (γ / 2) α₁ ∧ gaussParameterC γ (γ / 2) α₁ < 1 := by
  unfold gaussParameterC
  constructor <;> nlinarith

/-- **The reflected coefficient at real charges near `Q`**
(`DOZZ.degenerateFourPoint_diagonal_classification` and `DOZZ.gammaHalf_reflected_formula` at the
same charges): `R(α₁) C(2Q - α₁ - γ/2) = ρ C(α₁ - γ/2)`. -/
theorem reflected_coefficient_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hDiagonal : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            (‖gaussFMinus H a b c z‖ ^ 2 +
              gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2))
    (hReflected : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ → Q γ - α₁ < γ / 2 →
      (∃ ξ , 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
        γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
          let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
          let c := gaussParameterC γ (γ / 2) α₁
          ∀ z ∈ gaussCutPlane,
            fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
                  ‖gaussFMinus H a b c z‖ ^ 2 +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                    ‖gaussFPlus H a b c z‖ ^ 2)
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {B : ℝ → Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ}
    (hRD : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z)
    {α₁ : ℝ} (h1 : Q γ - γ / 16 < α₁) (h2 : α₁ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    reflectionR P γ μ α₁ (B α₁) Z * structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ =
      gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
          (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ := by
  have hc := gaussParameterC_half_mem hγ hγ2 h1 h2
  obtain ⟨B', Z', -, hRD', h37⟩ := hReflected hH α₁ h2 hs (by linarith)
    (by
      refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
      · nlinarith
      · set t := Q γ - α₁ with ht
        rw [show (α₁ + γ / 2 - Q γ) ^ 2 = (γ / 2 - t) ^ 2 by rw [ht]; ring]
        nlinarith)
  have h37' : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
          ‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
         reflectionR P γ μ α₁ (B' α₁) Z' *
          structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃  *
          ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 := by
    grind
  rw [reflectionR_eq_of_isReflectionData hRD' μ (hRD α₁ (by
      have h2γ : γ / 16 < 2 / γ := by
        rw [div_lt_div_iff₀ (by norm_num) hγ]
        nlinarith
      grind [Q]) h2), second_coefficient_of_classification hH (seeds_ne_int_of_mem_Ioo hc.1 hc.2) (hDiagonal hH α₁ h2 hs) h37']

/-- **The reflected shift and gluing from its inputs.** `hFirstShift` and `hFirstStrip` are the conclusions of
`DOZZ.reflectionR_first_shift_meromorphic` and `DOZZ.structureConstant_first_shift_strip` at the
given field, chaos, coupling and charges; `hDiagonal` and `hReflected` are those of the classification
`DOZZ.degenerateFourPoint_diagonal_classification` (at `χ = γ/2`) and the reflected diagonal formula
`DOZZ.gammaHalf_reflected_formula` at the fixed `α₂, α₃`. -/
theorem structureConstant_reflected_shift_and_gluing_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hFirstShift : ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
          ∃ h , 0 < h ∧ ∃ R : ℂ → ℂ,
            MeromorphicOn R {z | |z.im| < h} ∧
            (∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (B α) Z ) ∧
            ∀ᶠ z in codiscrete ℂ,
              R (z - γ / 2) =
                -(μ * Real.pi) * R z /
                  (lFun (- γ ^ 2  / 4) *
                    lFun (γ * z / 2 - γ ^ 2 / 4) *
                    lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hFirstStrip : ∃ h , 0 < h ∧ ∃ C : ℂ → ℂ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α , 2 * η < α → α < Q γ → C α =  structureConstant P M γ μ α α₂ α₃ ) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2))
    (hDiagonal : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            (‖gaussFMinus H a b c z‖ ^ 2 +
              gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2))
    (hReflected : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ → Q γ - α₁ < γ / 2 →
      (∃ ξ , 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
        γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
          let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
          let c := gaussParameterC γ (γ / 2) α₁
          ∀ z ∈ gaussCutPlane,
            fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
                  ‖gaussFMinus H a b c z‖ ^ 2 +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                    ‖gaussFPlus H a b c z‖ ^ 2) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)  := by
  obtain ⟨hη0, hηγ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  obtain ⟨B, Z, hSLP, hRD, h₁, hh₁, R, hRm, hRval, hRshift⟩ := hFirstShift
  obtain ⟨h₂, hh₂, C, hCm, hCval, hCshift⟩ := hFirstStrip
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  set h := min h₁ h₂ with hhdef
  have hh : 0 < h := lt_min hh₁ hh₂
  have hRm' : MeromorphicOn R (horizontalStrip h) := fun z hz =>
    hRm z (show _ < h₁ from lt_of_lt_of_le (show _ < h from hz) (min_le_left _ _))
  have hCm' : MeromorphicOn C (horizontalStrip h) := fun z hz =>
    hCm z (show _ < h₂ from lt_of_lt_of_le (show _ < h from hz) (min_le_right _ _))
  -- the reflected shift at real charges near `Q`
  set x₀ : ℝ := Q γ - γ / 32 with hx₀
  have hx₀1 : Q γ - γ / 16 < x₀ := by linarith
  have hx₀2 : x₀ < Q γ := by linarith
  set f : ℂ → ℂ := fun z => R (z + (γ / 2 : ℝ)) * C ((2 * Q γ - γ / 2 : ℝ) - z)
    with hfdef
  set g : ℂ → ℂ := fun z => (-(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃) *
    C (z + (-(γ / 2) : ℝ)) with hgdef
  have hEq : ∀ w ∈ horizontalStrip h, f =ᶠ[𝓝[≠] w] g := fun w hw =>
    ShiftGluing.meromorphicOn_eventuallyEq_of_frequently ((MeromorphicOn.comp_add_ofReal hRm' (γ / 2)).mul
                                                            (MeromorphicOn.comp_ofReal_sub hCm' (2 * Q γ - γ / 2))) (fun z hz =>
              ((MeromorphicAt.const _ z).mul ((meromorphic_shiftCoeffA (γ := γ)) z)).mul
                ((MeromorphicOn.comp_add_ofReal hCm' (-(γ / 2))) z hz))
      (isPreconnected_horizontalStrip (h := h)) (by
      change _ < h
      simpa using hh) hw
      ((tendsto_ofReal_nhdsNE x₀).frequently (show ∀ᶠ t : ℝ in 𝓝[≠] x₀, f t = g t by
      filter_upwards [((tendsto_ofReal_nhdsNE x₀).eventually
                         (ShiftGluing.eventually_comp_add ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hRshift)
                                                    (x₀ + γ / 2)))), eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (Ioo_mem_nhds hx₀1 hx₀2) fun t ht => ht)] with t ht hIt
      have := (show ∀ α₁ : ℝ, Q γ - γ / 16 < α₁ → α₁ < Q γ →
      R ((α₁ : ℂ) + γ / 2 - γ / 2) = -(μ * Real.pi : ℂ) * R ((α₁ : ℂ) + γ / 2) /
        (lFun (-((γ : ℂ) ^ 2) / 4) * lFun ((γ : ℂ) * ((α₁ : ℂ) + γ / 2) / 2 - (γ : ℂ) ^ 2 / 4) *
          lFun (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * ((α₁ : ℂ) + γ / 2) / 2)) →
      R ((α₁ : ℂ) + γ / 2) * C (2 * Q γ - (α₁ : ℂ) - γ / 2) =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α₁ (α₂ : ℂ) (α₃ : ℂ) *
          C ((α₁ : ℂ) - γ / 2) by
          intro α₁ h1 h2 hshift
          have hP1 := gaussCoefficientRatio_mul_eq_shiftCoeffA_half (α₂ := α₂) (α₃ := α₃) hγ
            (ne_of_lt (gaussParameterC_half_mem hγ hγ2 h1 h2).2)
          have hγα₁ : _ < γ * _ := mul_lt_mul_of_pos_left h2 hγ
          have hγα₁' : _ < γ * α₁ := mul_lt_mul_of_pos_left h1 hγ
          have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
          have hγsq : γ ^ 2 < 4 := by linarith only [mul_self_lt_mul_self hγ.le hγ2]
          rw [add_sub_cancel_right, show lFun _ *
              lFun _ *
              lFun _ =
              lFun _ * lFun _ *
                lFun _ by
              rw [show -((γ : ℂ) ^ 2) / 4 = -((γ / 2 : ℝ) : ℂ) ^ 2 by push_cast; ring,
                show (γ : ℂ) * ((α₁ : ℂ) + γ / 2) / 2 - (γ : ℂ) ^ 2 / 4 = ((γ / 2 : ℝ) : ℂ) * α₁ by
                  push_cast; ring,
                show (2 : ℂ) + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * ((α₁ : ℂ) + γ / 2) / 2 =
                  2 + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁ by push_cast; ring]] at hshift
          have hcoef' : R (α₁ : ℂ) * C (2 * Q γ - (α₁ : ℂ) - γ / 2) =
              (gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
                (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) : ℂ) *
                C ((α₁ : ℂ) - γ / 2) := by
            rw [hRval α₁ (by linarith) h2, show C _ =
              (structureConstant P M γ μ _ α₂ α₃ : ℂ) by
                rw [show (2 * Q γ - (α₁ : ℂ) - γ / 2) = ((2 * Q γ - α₁ - γ / 2 : ℝ) : ℂ) by simp]
                exact hCval _ (by linarith) (by linarith), show C _ = (structureConstant P M γ μ _ α₂ α₃ : ℂ) by
                rw [show ((α₁ : ℂ) - γ / 2) = ((α₁ - γ / 2 : ℝ) : ℂ) by simp]
                exact hCval _ (by linarith) (by linarith)]
            exact_mod_cast (reflected_coefficient_real P X M hγ hγ2 hDiagonal hReflected hH hRD h1 h2 (by linarith))
          rw [reflected_shift_algebra (mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ.ne') (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by
       rw [show (2 : ℂ) + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁ =
           ((2 + (γ / 2) ^ 2 - γ / 2 * α₁ : ℝ) : ℂ) by simp,
         show -((γ / 2 : ℝ) : ℂ) ^ 2 = ((-(γ / 2) ^ 2 : ℝ) : ℂ) by simp,
         show ((γ / 2 : ℝ) : ℂ) * α₁ = ((γ / 2 * α₁ : ℝ) : ℂ) by simp,
         lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
       exact_mod_cast mul_ne_zero (mul_ne_zero
         (lR_ne_zero_of_mem_neg (by linarith)
           (by linarith))
         (lR_ne_zero_of_mem_one_two (by linarith)
           (by linarith)))
         (lR_ne_zero_of_mem_one_two (by linarith)
           (by linarith))) hshift hcoef' hP1, show ((γ / 2 : ℝ) : ℂ) = (γ : ℂ) / 2 by simp]
          ring) t hIt.1 hIt.2 ht
      simp only [hfdef, hgdef]
      rw [show (t : ℂ) + ((γ / 2 : ℝ) : ℂ) = (t : ℂ) + γ / 2 by simp,
        show ((2 * Q γ - γ / 2 : ℝ) : ℂ) - (t : ℂ) = 2 * Q γ - (t : ℂ) - γ / 2 by push_cast; ring,
        show (t : ℂ) + ((-(γ / 2) : ℝ) : ℂ) = (t : ℂ) - γ / 2 by push_cast; ring]
      assumption).frequently)
  -- the gluing near every point of the strip
  have himsub (z : ℂ) (t : ℝ) : |((t : ℂ) - z).im| = |z.im| := by simp
  have himadd (z : ℂ) (t : ℝ) : |(z + (t : ℂ)).im| = |z.im| := by simp
  refine ⟨B, Z, hSLP, hRD, h / 2, half_pos hh, cutoffStrip (h / 2) C, cutoffStrip (h / 2) R,
    meromorphicOn_cutoffStrip hCm' (half_le_self hh.le),
    meromorphicOn_cutoffStrip hRm' (half_le_self hh.le), fun α h1 h2 => ?_, fun α h1 h2 => ?_,
    ?_, ?_⟩
  · rw [cutoffStrip_of_lt (by simpa using half_pos hh)]
    exact hCval α h1 h2
  · rw [cutoffStrip_of_lt (by simpa using half_pos hh)]
    exact hRval α h1 h2
  · rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
    intro x
    have hzero : ∀ z : ℂ, ¬ |z.im| < h / 2 → cutoffStrip _ C z =
        cutoffStrip _ R z * cutoffStrip (h / 2) C (2 * Q γ - z) := fun z hz => by
      rw [cutoffStrip_of_not_lt hz, cutoffStrip_of_not_lt hz, zero_mul]
    by_cases hx : |x.im| < h
    · filter_upwards [(show ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w, C z = R z * C (2 * Q γ - z) by
          intro w hw
          filter_upwards [(ShiftGluing.eventually_comp_sub ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hCshift) _)), (ShiftGluing.eventually_comp_sub (c := (γ / 2 : ℝ)) (hEq _ (by simpa [sub_eq_add_neg] using add_ofReal_mem_horizontalStrip (-(γ / 2)) hw)))] with z hz1 hz2
          simp only [hfdef, hgdef] at hz2
          rw [show z - ((γ / 2 : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ) = z by ring,
            show ((2 * Q γ - γ / 2 : ℝ) : ℂ) - (z - ((γ / 2 : ℝ) : ℂ)) = 2 * Q γ - z by push_cast; ring,
            show z - ((γ / 2 : ℝ) : ℂ) + ((-(γ / 2) : ℝ) : ℂ) = z - γ / 2 - γ / 2 by push_cast; ring,
            show z - ((γ / 2 : ℝ) : ℂ) = z - γ / 2 by push_cast; ring] at hz2
          rw [show z - ((γ / 2 : ℝ) : ℂ) + γ / 2 = z by push_cast; ring,
            show z - ((γ / 2 : ℝ) : ℂ) - γ / 2 = z - γ / 2 - γ / 2 by push_cast; ring,
            show z - ((γ / 2 : ℝ) : ℂ) = z - γ / 2 by push_cast; ring] at hz1
          rw [hz1, hz2]) x hx] with z hz
      by_cases hzk : |z.im| < h / 2
      · rwa [cutoffStrip_of_lt hzk, cutoffStrip_of_lt hzk, cutoffStrip_of_lt (by rwa [show (2 * (Q γ : ℂ) - z) = ((2 * Q γ : ℝ) : ℂ) - z by push_cast; ring, himsub])]
      · exact hzero z hzk
    · have hxo : h / 2 < |x.im| := by
        linarith
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hxo)] with z hz
      apply hzero <;> grind
  · rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
    intro x
    have hzero : ∀ z : ℂ, ¬ |z.im| < h / 2 →
        cutoffStrip _ R _ * cutoffStrip (h / 2) C (2 * Q γ - z - γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ (α₃ : ℂ) *
            cutoffStrip _ C _ := fun z hz => by
      have e1 : ¬ |(z + γ / 2).im| < h / 2 := by
        rwa [show z + (γ : ℂ) / 2 = z + ((γ / 2 : ℝ) : ℂ) by push_cast; ring, himadd]
      have e3 : ¬ |(z - γ / 2).im| < h / 2 := by
        rwa [show z - (γ : ℂ) / 2 = z + ((-(γ / 2) : ℝ) : ℂ) by push_cast; ring, himadd]
      rw [cutoffStrip_of_not_lt e1, cutoffStrip_of_not_lt e3, zero_mul, mul_zero]
    by_cases hx : |x.im| < h
    · filter_upwards [hEq x hx] with z hz
      by_cases hzk : |z.im| < h / 2
      · rw [cutoffStrip_of_lt (by rwa [show z + (γ : ℂ) / 2 = z + ((γ / 2 : ℝ) : ℂ) by push_cast; ring, himadd]), cutoffStrip_of_lt (by
            rwa [show 2 * (Q γ : ℂ) - z - γ / 2 = ((2 * Q γ - γ / 2 : ℝ) : ℂ) - z by push_cast; ring,
              himsub]), cutoffStrip_of_lt (by rwa [show z - (γ : ℂ) / 2 = z + ((-(γ / 2) : ℝ) : ℂ) by push_cast; ring, himadd])]
        simp only [hfdef, hgdef] at hz
        rw [show z + ((γ / 2 : ℝ) : ℂ) = z + γ / 2 by push_cast; ring,
          show ((2 * Q γ - γ / 2 : ℝ) : ℂ) - z = 2 * Q γ - z - γ / 2 by push_cast; ring,
          show z + ((-(γ / 2) : ℝ) : ℂ) = z - γ / 2 by push_cast; ring] at hz
        exact hz
      · exact hzero z hzk
    · have hxo : h / 2 < |x.im| := by
        linarith
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hxo)] with z hz
      exact hzero z (not_lt.mpr (le_of_lt hz))

/-- **The reflected shift and gluing from the two first shifts.** `hFirstShift`, `hFirstStrip` are the conclusions
of `reflectionR_first_shift_meromorphic` and `structureConstant_first_shift_strip` at the given
field, chaos, coupling and charges. -/
theorem structureConstant_reflected_shift_and_gluing_of_shifts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {γ μ η : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hη : 0 < η ∧ Q γ - 2 * η > γ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {α₂ α₃ : ℝ} (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ) (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) (hFirstShift : ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
          ∃ h , 0 < h ∧ ∃ R ,
            MeromorphicOn R {z | |z.im| < h} ∧
            (∀ α , γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
            ∀ᶠ z in codiscrete ℂ,
              R (z - γ / 2) =
                -(μ * Real.pi) * R z /
                  (lFun (- γ ^ 2  / 4) *
                    lFun (γ * z / 2 - γ ^ 2 / 4) *
                    lFun (2 + γ ^ 2 / 2 - γ * z / 2))) (hFirstStrip : ∃ h , 0 < h ∧ ∃ C ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α , 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C α =
                   structureConstant P M γ μ α α₂ α₃ ) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R α =
                   reflectionR P γ μ α (B α) Z ) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)  :=
  structureConstant_reflected_shift_and_gluing_of_deps P X M γ μ η hγ hγ2 hμ hη α₂ α₃ hα₂ hα₃
    hFirstShift hFirstStrip
    (fun hH α₁ hα₁ hs => degenerateFourPoint_diagonal_classification hH hγ hγ2 hμ (Or.inl rfl) hα₁ hα₂.2 hα₃.2 hs hX hM)
    fun hH α₁ hα₁ hs hreflect hnear => gammaHalf_reflected_formula hH hγ hγ2 hμ hα₁ hα₂.2 hα₃.2 hs hreflect hnear hX hM

end DOZZ.Proofs
