module

public import DOZZ.Hypergeom.ClassificationDiagonalConstraint
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Hypergeom.PhysicalRange
public import DOZZ.Hypergeom.ODE.PathContinuation
public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Complex.Basic
public import DOZZ.Hypergeom.GaussConnectionMinus
public import DOZZ.Hypergeom.GaussConnectionMinus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Data.Nat.Basic
public import DOZZ.Hypergeom.ODE.LiftUniqueness
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public noncomputable section

open Filter Set unitInterval
open scoped Topology

namespace DOZZ.Proofs

theorem hermitianQuadraticTensor_realDiagonal_eq
    {f g : ℂ → ℂ} (α δ : ℝ) (z : ℂ) :
    hermitianQuadraticTensor f g α 0 0 δ z =
      (α * Complex.normSq (f z) + δ * Complex.normSq (g z) : ℝ) := by
  simp only [hermitianQuadraticTensor, zero_mul, add_zero]
  calc
    _ = (α : ℂ) * (f z * star (f z)) +
        (δ : ℂ) * (g z * star (g z)) := by ring
    _ = _ := by
      rw [complex_mul_star_eq_normSq, complex_mul_star_eq_normSq]
      simp

theorem real_open_unit_not_int {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ n : ℤ, x ≠ n := by
  intro n hn
  have hnreal0 : (0 : ℝ) ≤ n := by linarith
  have hnreal1 : (n : ℝ) < 1 := by linarith
  have hn0 : 0 ≤ n := by exact_mod_cast hnreal0
  have hn1 : n < 1 := by exact_mod_cast hnreal1
  have hnzero : n = 0 := by omega
  simp_all

variable {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)

include hH in
/-- In the strict physical range, continuity at zero fixes the coefficient in
[KRV, (Fundrelation1)] to `T 0`. -/
theorem real_gauss_solution_physical_normalization {γ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (hχ : χ = γ / 2 ∨ χ = 2 / γ) (hsum : 2 * Q γ + χ < α₁ + α₂ + α₃) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {T : ℂ → ℝ} (hT : IsRealGaussSolution (gaussParameterA γ χ α₁ α₂ α₃)
      (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) T) (hcont : ContinuousAt T 0) :
    ∀ z ∈ gaussCutPlane,
      T z = T 0 *
        (‖gaussFMinus H (gaussParameterA γ χ α₁ α₂ α₃)
          (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) z‖ ^ 2 +
        gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃)
          (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) *
          ‖gaussFPlus H (gaussParameterA γ χ α₁ α₂ α₃)
            (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) z‖ ^ 2) := by
  let a := gaussParameterA γ χ α₁ α₂ α₃
  let b := gaussParameterB γ χ α₁ α₂ α₃
  let c := gaussParameterC γ χ α₁
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, _, hK₂⟩ :=
    gauss_physical_parameter_range hγ hγ₂ hχ hsum hα₁ hα₂ hα₃
  obtain ⟨coeff, hcoeff, _⟩ :=
    (show ∃! coeff : ℝ, ∀ z ∈ gaussCutPlane, T z = coeff * (‖gaussFMinus H a b c z‖ ^ 2 + gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2) by
      obtain ⟨v, hv, hv_unique⟩ :=
        (show ∃! v : ℝ × ℝ, gaussK₁ a b c * v.1 + gaussK₂ a b c * v.2 = 0 ∧ ∀ z ∈ gaussCutPlane, T z = v.1 * ‖gaussFMinus H a b c z‖ ^ 2 + v.2 * ‖gaussFPlus H a b c z‖ ^ 2 by
          have hc := (real_open_unit_not_int (by linarith) hc1)
          obtain ⟨α, δ, hrep, hconstraint⟩ :=
            realGaussSolution_canonical_diagonal_constraint hH hT hc (real_open_unit_not_int hδ hδ1)
          refine ⟨(α, δ), ⟨hconstraint, hrep⟩, ?_⟩
          intro v hv
          have hzero := gauss_local_basis_zero (c := (c : ℂ)) (a : ℂ) hH (b : ℂ) (by
              intro n hn
              apply hc n
              exact_mod_cast hn)
          have hmid :  1 / 2  ∈ gaussCutPlane := by norm_num [gaussCutPlane]
          have hWr := (hzero.2.2.1 _ hmid).2.2
          have h1c : (1 : ℂ) - c ≠ 0 := by
            intro he
            apply hc 1
            have hreal : c = (1 : ℝ) := by exact_mod_cast (sub_eq_zero.mp he).symm
            grind
          have hpow0 : (1 / 2 : ℂ) ^ (-(c : ℂ)) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (by simp)
          have hpow1 : (1 - (1 / 2 : ℂ)) ^
              ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
          have hcoeff := hermitianTensor_coefficients_eq_of_eqOn gaussCutPlane_isOpen (hzero.1.analyticOnNhd gaussCutPlane_isOpen) (hzero.2.1.analyticOnNhd gaussCutPlane_isOpen) hmid α 0 0 δ v.1 0 0 v.2 (by grind) (by
              intro z hz
              have hreal : α * ‖gaussFMinus H a b c z‖ ^ 2 +
                  δ * ‖gaussFPlus H a b c z‖ ^ 2 =
                  v.1 * ‖gaussFMinus H a b c z‖ ^ 2 +
                    v.2 * ‖gaussFPlus H a b c z‖ ^ 2 := by
                grind
              exact ((hermitianQuadraticTensor_realDiagonal_eq _ _ _).trans (by rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq])).trans ((congrArg Complex.ofReal hreal).trans (Eq.trans (by rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]) (hermitianQuadraticTensor_realDiagonal_eq v.1 v.2 z).symm)))
          apply Prod.ext
          · exact Complex.ofReal_injective hcoeff.1.symm
          · exact Complex.ofReal_injective hcoeff.2.2.2.symm)
      have hratio := gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero c hK₂.ne'
      have hratio' : gaussK₁ a b c +
          gaussCoefficientRatio a b c * gaussK₂ a b c = 0 := by
        grind
      have hv₂ : v.2 = gaussCoefficientRatio a b c * v.1 := by
        grind
      refine ⟨v.1, ?_, ?_⟩
      · grind
      · intro coeff hcoeff
        have hconstraint : gaussK₁ a b c * coeff +
            gaussK₂ a b c * (gaussCoefficientRatio a b c * coeff) = 0 := by
          grind
        have hrepresentation : ∀ z ∈ gaussCutPlane,
            T z = coeff * ‖gaussFMinus H a b c z‖ ^ 2 +
              (gaussCoefficientRatio a b c * coeff) *
                ‖gaussFPlus H a b c z‖ ^ 2 := by
          grind
        have hv_eq := hv_unique (coeff, gaussCoefficientRatio a b c * coeff)
          ⟨hconstraint, hrepresentation⟩
        grind)
  let F : Filter ℝ := nhdsWithin 0 (Ioi 0)
  have hrealCast : Tendsto (fun x : ℝ => (x : ℂ)) F (nhds 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp
                                                            (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hcN (n : ℕ) : c ≠ -(n : ℂ) := by
    intro hn
    have hreal : c = -(n : ℝ) := by exact_mod_cast hn
    grind
  have hminus : Tendsto
      (fun x : ℝ => gaussFMinus H (a : ℂ) (b : ℂ) _ _) F _ := (gaussFamily_tendsto_one_at_zero hH _ _ _ hcN).comp hrealCast
  have hcplus (n : ℕ) : (2 - (c : ℂ)) ≠ -(n : ℂ) := by
    intro hn
    have hnRe : 2 - c = -(n : ℝ) := congrArg Complex.re hn
    grind
  have hplus : Tendsto
      (fun x : ℝ => gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) F (nhds 0) := by
    simpa [gaussFPlus] using (show Tendsto (fun x : ℝ => (x : ℂ) ^ (1 - (c : ℂ))) _ _ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        let F : Filter ℝ := nhdsWithin 0 (Ioi 0)
        let e : ℝ := 1 - c
        have he : 0 < e := by positivity
        have hreal : Tendsto (fun x  => x ^ e) F (nhds 0) := by
          have hid : Tendsto (fun x : ℝ => x) F _ :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          have hconst : Tendsto _ F (nhds e) := tendsto_const_nhds
          have h := (Real.continuousAt_rpow _ (Or.inr he)).tendsto.comp
            (hid.prodMk_nhds hconst)
          grind [Function.comp_def, Real.zero_rpow]
        have hnorm : (fun x : ℝ => ‖(x : ℂ) ^ (1 - (c : ℂ))‖) =ᶠ[F]
             fun x : ℝ => x ^ e  := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hbase : (x : ℂ) = _ := rfl
          rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hx]
          rfl
        rw [tendsto_congr' hnorm]
        assumption).mul ((gaussFamily_tendsto_one_at_zero hH _ _ _ hcplus).comp hrealCast)
  have hminusNorm : Tendsto
      (fun x : ℝ => ‖gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)‖) F (nhds 1) := by
    simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hminus
  have hplusNorm : Tendsto
      (fun x : ℝ => ‖gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)‖) F (nhds 0) := by
    simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hplus
  have hcut : ∀ᶠ x : ℝ in F, (x : ℂ) ∈ gaussCutPlane := by
    filter_upwards [self_mem_nhdsWithin, (Filter.Eventually.filter_mono nhdsWithin_le_nhds
                                      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)))] with x hx hxlt
    tauto
  have hRHS'  :=
    (hcont.tendsto.comp hrealCast).congr' (by
      filter_upwards [hcut] with x hx
      exact hcoeff _ hx)
  have hcoeff0  := tendsto_nhds_unique' (by infer_instance) (by simpa using tendsto_const_nhds.mul ((show Tendsto
      (fun x : ℝ => ‖gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)‖ ^ 2) F (nhds 1) by simpa using hminusNorm.pow 2).add (tendsto_const_nhds.mul (by exact hplusNorm.pow 2)))) hRHS'
  grind

/-- A weighted real diagonal form remains diagonal under a real connection matrix whenever its
weighted off-diagonal coefficient vanishes. This version does not normalize either diagonal
weight, so it also covers zero weights. -/
theorem real_diagonal_normSq_connection_change
    (α δ u v w x : ℝ) (f g : ℂ)
    (hcross : α * u * v + δ * w * x = 0) :
    α * Complex.normSq (u * f + v * g) +
        δ * Complex.normSq (w * f + x * g) =
      (α * u ^ 2 + δ * w ^ 2) * Complex.normSq f +
        (α * v ^ 2 + δ * x ^ 2) * Complex.normSq g := by
  have hcrossUV :
      ((u : ℂ) * f * star ((v : ℂ) * g)).re =
         u * v  * (f * (starRingEnd ℂ) g).re := by
    calc
      _ =
          (((u * v : ℝ) : ℂ) * (f * star g)).re := by
            rw [show star _ = (v : ℂ) * star g by simp]
            apply congrArg Complex.re
            push_cast
            ring
      _ = _ := Complex.re_ofReal_mul _ _
  have hcrossWX :
      ((w : ℂ) * f * star ((x : ℂ) * g)).re =
         w * x  * (f * (starRingEnd ℂ) g).re := by
    calc
      _ =
          (((w * x : ℝ) : ℂ) * (f * star g)).re := by
            rw [show star _ = (x : ℂ) * star g by simp]
            apply congrArg Complex.re
            push_cast
            ring
      _ = _ := Complex.re_ofReal_mul _ _
  rw [Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  simp only [Complex.star_def] at hcrossUV hcrossWX
  grind

include hH

/-- The diagonal norm-square connection identity uses only the undivided coefficient constraint, and
therefore also covers the `K₂ = 0` case. -/
theorem gauss_diagonal_one_basis_of_constraint {a b c : ℝ} (α δ : ℝ) (hc : ∀ n : ℤ, c ≠ n) (hδint : ∀ n : ℤ, c - a - b ≠ n) (hconstraint : gaussK₁ a b c * α + gaussK₂ a b c * δ = 0) :
    ∀ z ∈ gaussCutPlane,
      α * ‖gaussFMinus H a b c z‖ ^ 2 + δ * ‖gaussFPlus H a b c z‖ ^ 2 =
        (α * (Real.Gamma c * Real.Gamma (c - a - b) *
            (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹) ^ 2 +
          δ * (Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
            (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) ^ 2) *
            ‖gaussGMinus H a b c z‖ ^ 2 +
        (α * (Real.Gamma c * Real.Gamma (a + b - c) *
            (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) ^ 2 +
          δ * (Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
            (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹) ^ 2) *
            ‖gaussGPlus H a b c z‖ ^ 2 := by
  let u  := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v  := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w  := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x  := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  have hδcast : (c - a - b : ℝ) = c - (a : ℂ) - (b : ℂ) := by
    simp
  have hnegδcast : ((a + b - c : ℝ) : ℂ) = (a : ℂ) + (b : ℂ) - (c : ℂ) := by
    simp
  have h2cCast : ((2 - c : ℝ) : ℂ) = (2 : ℂ) - (c : ℂ) := by simp
  have h1aCast : ((1 - a : ℝ) : ℂ) = (1 : ℂ) - (a : ℂ) := by simp
  have h1bCast : ((1 - b : ℝ) : ℂ) = (1 : ℂ) - (b : ℂ) := by simp
  have hac1Cast : ((a - c + 1 : ℝ) : ℂ) = (a : ℂ) - (c : ℂ) + 1 := by
    simp
  have hbc1Cast : ((b - c + 1 : ℝ) : ℂ) = (b : ℂ) - (c : ℂ) + 1 := by
    simp
  have hU : gaussConnectionMinusGammaCoefficient₁ (a, b, c) = (u : ℂ) := by
    dsimp [gaussConnectionMinusGammaCoefficient₁, u]
    rw [← hδcast, ← show ((c - a : ℝ) : ℂ) = (c : ℂ) - (a : ℂ) by simp, ← show ((c - b : ℝ) : ℂ) = (c : ℂ) - (b : ℂ) by simp]
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hV : gaussConnectionMinusGammaCoefficient₂ (a, b, c) = (v : ℂ) := by
    dsimp [gaussConnectionMinusGammaCoefficient₂, v]
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hW : gaussConnectionPlusGammaCoefficient₁ (a, b, c) = (w : ℂ) := by
    dsimp [gaussConnectionPlusGammaCoefficient₁, w]
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hX : gaussConnectionPlusGammaCoefficient₂ (a, b, c) = (x : ℂ) := by
    dsimp [gaussConnectionPlusGammaCoefficient₂, x]
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hUGamma : Complex.Gamma c * Complex.Gamma (c - a - b) *
      (Complex.Gamma (c - a))⁻¹ *
        (Complex.Gamma (c - b))⁻¹ = u := by
    assumption
  have hVGamma : Complex.Gamma c * Complex.Gamma (a + b - c) *
      (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ = v := by
    assumption
  have hWGamma : Complex.Gamma (2 - c) *
      Complex.Gamma (c - a - b) *
        (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹ = w := by
    assumption
  have hXGamma : Complex.Gamma (2 - c) *
      Complex.Gamma (a + b - c) *
        (Complex.Gamma (a - (c : ℂ) + 1))⁻¹ *
          (Complex.Gamma ((b : ℂ) - (c : ℂ) + 1))⁻¹ = (x : ℂ) := by
    assumption
  have hcC (n : ℤ) : (c : ℂ) ≠ (n : ℂ) := by
    intro hn
    apply hc n
    exact_mod_cast hn
  have hδC (n : ℤ) : (c : ℂ) - (a : ℂ) - (b : ℂ) ≠ (n : ℂ) := by
    intro hn
    apply hδint n
    have hnCast : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
    apply Complex.ofReal_injective
    grind
  have hminus := gauss_connection_minus hH hcC hδC
  have hplus := gauss_connection_plus hH hcC hδC
  have hcross : (α : ℂ) * gaussConnectionMinusGammaCoefficient₁ (a, b, c) * gaussConnectionMinusGammaCoefficient₂ (a, b, c) + (δ : ℂ) * gaussConnectionPlusGammaCoefficient₁ (a, b, c) * gaussConnectionPlusGammaCoefficient₂ (a, b, c) = 0 := by
      let u  := Real.Gamma c * Real.Gamma (c - a - b) *
        (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
      let v  := Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
      let w  := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
        (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
      let x  := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
      have hUV : u * v =
          Real.Gamma (c - a - b) * Real.Gamma (a + b - c) * gaussK₁ a b c := by
        dsimp [u, v, gaussK₁]
        ring
      have hWX : w * x =
          Real.Gamma (c - a - b) * Real.Gamma (a + b - c) * gaussK₂ a b c := by
        dsimp [w, x, gaussK₂]
        ring
      rw [show gaussConnectionMinusGammaCoefficient₁ _ = (u : ℂ) by
          assumption, show gaussConnectionMinusGammaCoefficient₂ _ = (v : ℂ) by
          assumption, show gaussConnectionPlusGammaCoefficient₁ _ = (w : ℂ) by
          assumption, show gaussConnectionPlusGammaCoefficient₂ _ = (x : ℂ) by
          assumption]
      exact_mod_cast  by grind
  rw [hU, hV, hW, hX] at hcross
  intro z hz
  have hminus' : gaussFMinus H a b c z =
      u * gaussGMinus H a b c z +
        v * gaussGPlus H a b c z := by
    grind
  have hplus' : gaussFPlus H a b c z =
      w * gaussGMinus H a b c z +
        x * gaussGPlus H a b c z := by
    grind
  calc
    _ = α * Complex.normSq (gaussFMinus H a b c z) +
        δ * Complex.normSq (gaussFPlus H a b c z) := by
      simp only [← Complex.normSq_eq_norm_sq]
    _ = _ := (Eq.trans (by grind) (real_diagonal_normSq_connection_change α δ u v w x
                       (gaussGMinus H a b c z)
                       (gaussGPlus H a b c z) (by
                         apply Complex.ofReal_injective
                         exact_mod_cast hcross))).trans (by
          grind [Complex.normSq_eq_norm_sq])

end DOZZ.Proofs

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

namespace DOZZ.Proofs

end DOZZ.Proofs

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

namespace DOZZ.Proofs

end DOZZ.Proofs
