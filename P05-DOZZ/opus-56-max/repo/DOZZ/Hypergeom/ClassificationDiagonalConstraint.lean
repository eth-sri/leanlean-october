module

public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
import Mathlib.Analysis.Complex.RealDeriv
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ODE.PathContinuation
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import DOZZ.Hypergeom.GaussConnectionMinus
public import DOZZ.Hypergeom.GaussConnectionMinus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public noncomputable section

open Filter
open scoped Topology ComplexConjugate

namespace DOZZ.Proofs

variable {H : ℂ → ℂ → ℂ → ℂ → ℂ} {a : ℝ} (hH : IsGaussHypergeometricFamily H) {b c : ℝ} {z : ℂ}
  {f : ℂ → ℂ} {r : ℂ} {T : ℂ → ℝ} {g : ℂ → ℂ} (hT : IsRealGaussSolution a b c T)
  (hf : AnalyticOnNhd ℂ f gaussCutPlane) (hc : ∀ n : ℤ, c ≠ (n : ℝ))
  (hg : AnalyticOnNhd ℂ g gaussCutPlane) (hz : 0 < z.im)

/-- The two Cramer coefficients reconstruct both the value and its first `∂z`
derivative from a nonvanishing analytic Wronskian pair. -/
theorem realGaussCramer_reconstruct (hW : gaussCramerWronskian f g z ≠ 0) :
     T z  = gaussCramerCoefficient₁ T f g z * f z +
        gaussCramerCoefficient₂ T f g z * g z ∧
      wirtingerZ (fun w =>  T w ) z =
        gaussCramerCoefficient₁ T f g z * deriv f z +
          gaussCramerCoefficient₂ T f g z * deriv g z := by
  let A := gaussCramerNumerator₁ T g z
  let B := gaussCramerNumerator₂ T f z
  let W := gaussCramerWronskian f g z
  have hA : A * f z + B * g z = (T z : ℂ) * W := by
    dsimp [A, B, W, gaussCramerNumerator₁, gaussCramerNumerator₂,
      gaussCramerWronskian]
    ring
  have hB : A * deriv f z + B * deriv g z =
      wirtingerZ (fun w => (T w : ℂ)) z * W := by
    dsimp [A, B, W, gaussCramerNumerator₁, gaussCramerNumerator₂,
      gaussCramerWronskian]
    ring
  constructor
  · change _ =  A * W⁻¹  * _ +  B * W⁻¹  * _
    grind
  · change _ =
       A * W⁻¹  * _ +  B * W⁻¹  * _
    grind

include hT hf hg

/-- The conjugates of the Cramer coefficients are holomorphic on the slit plane. -/
theorem realGaussCramer_conjugates_analytic (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    AnalyticOnNhd ℂ (fun z => star (gaussCramerCoefficient₁ T f g z)) gaussCutPlane ∧
      AnalyticOnNhd ℂ (fun z => star (gaussCramerCoefficient₂ T f g z)) gaussCutPlane := by
  have hcoeff := realGaussCramerCoefficients_wirtingerZ_eq_zero hT hf hg hODEf hODEg hW
  exact ⟨(show DifferentiableOn ℂ
      _ gaussCutPlane by
      intro z hz
      obtain ⟨hαAt, hαz, _, _⟩ := hcoeff z hz
      exact (differentiableAt_star_of_wirtingerZ_eq_zero hαAt hαz).differentiableWithinAt).analyticOnNhd gaussCutPlane_isOpen,
    (show DifferentiableOn ℂ
      _ gaussCutPlane by
      intro z hz
      obtain ⟨_, _, hβAt, hβz⟩ := hcoeff z hz
      exact (differentiableAt_star_of_wirtingerZ_eq_zero hβAt hβz).differentiableWithinAt).analyticOnNhd gaussCutPlane_isOpen⟩

/-- The first conjugate Wirtinger derivative of a real Gauss solution is the corresponding
combination of conjugate derivatives of its Cramer coefficients. -/
theorem realGaussCramer_wirtingerBar_expansion (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∀ z ∈ gaussCutPlane,
      wirtingerBar (fun w =>  T w ) z =
        f z * wirtingerBar (gaussCramerCoefficient₁ T f g) z +
          g z * wirtingerBar (gaussCramerCoefficient₂ T f g) z := by
  intro z hz
  have hzReg  := gaussCutPlane_subset_regularPlane hz
  have hTAtReal  :=
    (hT.1 z hzReg).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hzReg)
  obtain ⟨hαAt, _, hβAt, _⟩ := realGaussCramerCoefficients_wirtingerZ_eq_zero hT hf hg hODEf hODEg hW z hz
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  have hsumAt : DifferentiableAt ℝ
      (fun w => gaussCramerCoefficient₁ T f g w * f w +
        gaussCramerCoefficient₂ T f g w * g w) z := by
    fun_prop
  exact (wirtingerBar_congr_of_eventuallyEq ((show ContDiffAt ℝ .. by
      change ContDiffAt ℝ 2 (fun w => Complex.ofRealCLM _) z
      fun_prop).differentiableAt (by norm_num)) hsumAt (by
      filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw
      grind [realGaussCramer_reconstruct])).trans (by
          have h₁At : DifferentiableAt ℝ
              (fun w => _ * f w) z :=
            hαAt.mul (hfAt.restrictScalars ℝ)
          have h₂At : DifferentiableAt ℝ
              (fun w => _ * g w) z :=
            hβAt.mul (hgAt.restrictScalars ℝ)
          simp [wirtingerBar_add h₁At h₂At, wirtingerBar_mul hαAt (hfAt.restrictScalars ℝ), wirtingerBar_mul hβAt (hgAt.restrictScalars ℝ), wirtingerBar_eq_zero_of_differentiableAt hfAt, wirtingerBar_eq_zero_of_differentiableAt hgAt])

/-- After expanding the conjugated real PDE in a holomorphic fundamental pair, the two Cramer
coefficients' conjugate Gauss residuals have zero basis-weighted sum. -/
theorem realGaussCramer_conjugate_pde_expansion (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∀ z ∈ gaussCutPlane,
      f z * (wirtingerBar (fun w => wirtingerBar
          (gaussCramerCoefficient₁ T f g) w) z +
          star ((c - z * (a + b + 1)) / (z * (1 - z))) *
            wirtingerBar (gaussCramerCoefficient₁ T f g) z -
          star (a * b / (z * (1 - z))) *
            gaussCramerCoefficient₁ T f g z) +
        g z * (wirtingerBar (fun w => wirtingerBar
          (gaussCramerCoefficient₂ T f g) w) z +
          star ((c - z * (a + b + 1)) / (z * (1 - z))) *
            wirtingerBar (gaussCramerCoefficient₂ T f g) z -
          star (a * b / (z * (1 - z))) *
            gaussCramerCoefficient₂ T f g z) = 0 := by
  intro z hz
  have hPDE : wirtingerBar (fun w => wirtingerBar (fun u => (T u)) w) z + star ((c - z * (a + b + 1)) / (z * (1 - z))) * wirtingerBar (fun w => (T w)) z - star (a * b / (z * (1 - z))) * (T z) = 0 := by
      let t : ℂ → ℂ := fun w =>  T w 
      have hself : (fun w => star (t w)) = t := by
        funext w
        simp [t]
      have hconj :
          star (wirtingerZ (wirtingerZ t) z) +
            star ((c - z * (a + b + 1)) / (z * (1 - z))) *
              star (wirtingerZ t z) -
            star (a * b / (z * (1 - z))) * t z = 0 := by
        simpa using  congrArg star (hT.2 z (gaussCutPlane_subset_regularPlane hz)) 
      rw [show wirtingerBar (fun w => wirtingerBar t w) z = star (wirtingerZ (fun w => wirtingerZ t w) z) by
          unfold wirtingerBar
          simp_all]
      have hbar : wirtingerBar t z = star (wirtingerZ t z) := by
        unfold wirtingerBar
        grind
      grind
  have hbar := realGaussCramer_wirtingerBar_expansion hT hf hg hODEf hODEg hW z hz
  have hbarbar := (show ∀ z ∈ gaussCutPlane, wirtingerBar (wirtingerBar fun u => (T u)) z = f z * wirtingerBar (wirtingerBar (gaussCramerCoefficient₁ T f g)) z + g z * wirtingerBar (wirtingerBar (gaussCramerCoefficient₂ T f g)) z by
      intro z hz
      have hzReg  := gaussCutPlane_subset_regularPlane hz
      have hTAtReal  :=
        (hT.1 z hzReg).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hzReg)
      let t0 : ℂ → ℂ := fun w => (T w)
      have hself : (fun w => star (t0 w)) = t0 := by
        funext w
        simp [t0]
      have hconjAnalytic := realGaussCramer_conjugates_analytic hT hf hg hODEf hODEg hW
      have hαBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
        gaussCutPlane_isOpen hconjAnalytic.1 hz
      have hβBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
        gaussCutPlane_isOpen hconjAnalytic.2 hz
      have hfAt := (hf z hz).differentiableAt
      have hgAt := (hg z hz).differentiableAt
      have hS₁At : DifferentiableAt ℝ
          (fun w => _ * wirtingerBar ..) z :=
        (hfAt.restrictScalars ℝ).mul hαBarAt
      have hS₂At : DifferentiableAt ℝ
          (fun w => _ * wirtingerBar ..) z :=
        (hgAt.restrictScalars ℝ).mul hβBarAt
      have hSAt : DifferentiableAt ℝ (fun w =>
                       f w * wirtingerBar (gaussCramerCoefficient₁ T f g) w +
                         g w * wirtingerBar (gaussCramerCoefficient₂ T f g) w) z := by
        fun_prop
      exact (wirtingerBar_congr_of_eventuallyEq (by
          rw [show (wirtingerBar t0) =
            (fun w => star (wirtingerZ t0 w)) by
              funext w
              unfold wirtingerBar
              grind]
          exact Complex.differentiable_conj.differentiableAt.comp z (differentiableAt_wirtingerZ_of_contDiffAt_two (by
                                                                       change ContDiffAt ℝ 2 (fun w => Complex.ofRealCLM _) z
                                                                       fun_prop))) hSAt (by
          filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw
          apply realGaussCramer_wirtingerBar_expansion <;> assumption)).trans ((wirtingerBar_add hS₁At hS₂At).trans (by
                                                            simp [wirtingerBar_mul (hfAt.restrictScalars ℝ) hαBarAt, wirtingerBar_mul (hgAt.restrictScalars ℝ) hβBarAt, wirtingerBar_eq_zero_of_differentiableAt hfAt, wirtingerBar_eq_zero_of_differentiableAt hgAt]))) z hz
  grind [realGaussCramer_reconstruct]

/-- A real Gauss solution is a Hermitian tensor in any global analytic Gauss fundamental pair on
the slit plane. The constant coefficient matrix from the Cramer expansion is symmetrized using
the pointwise reality of the solution. -/
theorem realGaussCramer_hermitian_representation (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∃ α δ : ℝ, ∃ β , ∀ z ∈ gaussCutPlane,
       T z  =
        f z * star (α * f z + β * g z) +
          g z * star (star β * f z + δ * g z) := by
  obtain ⟨u, v, hcoords⟩ := (show ∃ u v : ℂ × ℂ, ∀ z ∈ gaussCutPlane, star (gaussCramerCoefficient₁ T f g z) = u.1 * f z + u.2 * g z ∧ star (gaussCramerCoefficient₂ T f g z) = v.1 * f z + v.2 * g z by
      have hconjAnalytic := realGaussCramer_conjugates_analytic hT hf hg hODEf hODEg hW
      have hconjODE : (∀ z ∈ gaussCutPlane, gaussHolomorphicOperator (a : ℂ) (b : ℂ) (c : ℂ) (fun w => star (gaussCramerCoefficient₁ T f g w)) z = 0) ∧ (∀ z ∈ gaussCutPlane, gaussHolomorphicOperator (a : ℂ) (b : ℂ) (c : ℂ) (fun w => star (gaussCramerCoefficient₂ T f g w)) z = 0) := by
          have hconjAnalytic := realGaussCramer_conjugates_analytic hT hf hg hODEf hODEg hW
          have hres : ∀ z ∈ gaussCutPlane, wirtingerBar (fun w => wirtingerBar (gaussCramerCoefficient₁ T f g) w) z + star (((c : ℂ) - z * ((a : ℂ) + b + 1)) / (z * (1 - z))) * wirtingerBar (gaussCramerCoefficient₁ T f g) z - star ((a : ℂ) * b / (z * (1 - z))) * gaussCramerCoefficient₁ T f g z = 0 ∧ wirtingerBar (fun w => wirtingerBar (gaussCramerCoefficient₂ T f g) w) z + star (((c : ℂ) - z * ((a : ℂ) + b + 1)) / (z * (1 - z))) * wirtingerBar (gaussCramerCoefficient₂ T f g) z - star ((a : ℂ) * b / (z * (1 - z))) * gaussCramerCoefficient₂ T f g z = 0 := by
              intro z hz
              let α  := gaussCramerCoefficient₁ T f g
              let β  := gaussCramerCoefficient₂ T f g
              let p : ℂ → ℂ := fun w =>
                ((c : ℂ) - w * ((a : ℂ) + b + 1)) / (w * (1 - w))
              let q : ℂ → ℂ := fun w => (a : ℂ) * b / (w * (1 - w))
              let R₁ : ℂ → ℂ := fun w =>
                wirtingerBar (wirtingerBar α) w +
                  star (p w) * wirtingerBar α w - star (q w) * α w
              let R₂ : ℂ → ℂ := fun w =>
                wirtingerBar (wirtingerBar β) w +
                  star (p w) * wirtingerBar β w - star (q w) * β w
              have hzReg  := gaussCutPlane_subset_regularPlane hz
              have hden  :=
                mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
              have hpAt : DifferentiableAt ℂ p z := by
                fun_prop
              have hqAt : DifferentiableAt ℂ q z := by
                fun_prop
              have hpStarAt : DifferentiableAt ℝ (fun w => star (p w)) z := (Complex.differentiable_conj.differentiableAt (x := p z)).comp z (hpAt.restrictScalars ℝ)
              have hqStarAt : DifferentiableAt ℝ (fun w => star (q w)) z := (Complex.differentiable_conj.differentiableAt (x := q z)).comp z (hqAt.restrictScalars ℝ)
              obtain ⟨hαAt, hαz, hβAt, hβz⟩ := realGaussCramerCoefficients_wirtingerZ_eq_zero hT hf hg hODEf hODEg hW z hz
              have hconjAnalytic := realGaussCramer_conjugates_analytic hT hf hg hODEf hODEg hW
              have hαConj : AnalyticOnNhd ℂ (fun w => star (α w)) gaussCutPlane := hconjAnalytic.1
              have hβConj : AnalyticOnNhd ℂ (fun w => star (β w)) gaussCutPlane := hconjAnalytic.2
              have hαBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
                gaussCutPlane_isOpen hαConj hz
              have hβBarAt := differentiableAt_wirtingerBar_of_analytic_conjugate
                gaussCutPlane_isOpen hβConj hz
              have hαBarBarAt := differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate
                gaussCutPlane_isOpen hαConj hz
              have hβBarBarAt := differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate
                gaussCutPlane_isOpen hβConj hz
              have hβBarBarZ := wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate
                gaussCutPlane_isOpen hβConj hz
              have hpStarZ := wirtingerZ_star_eq_zero_of_differentiableAt hpAt
              have hqStarZ := wirtingerZ_star_eq_zero_of_differentiableAt hqAt
              have hR₁pAt : DifferentiableAt ℝ (fun w => _ * wirtingerBar α w) z :=
                hpStarAt.mul hαBarAt
              have hR₁qAt : DifferentiableAt ℝ (fun w => _ * α w) z :=
                hqStarAt.mul hαAt
              have hR₂pAt : DifferentiableAt ℝ (fun w => _ * wirtingerBar β w) z :=
                hpStarAt.mul hβBarAt
              have hR₂qAt : DifferentiableAt ℝ (fun w => _ * β w) z :=
                hqStarAt.mul hβAt
              have hR₁At : DifferentiableAt ℝ R₁ z := by
                fun_prop
              have hR₂At : DifferentiableAt ℝ R₂ z := by
                fun_prop
              have hR₁qZ : wirtingerZ (fun w => star (q w) * α w) z = 0 := by
                grind [wirtingerZ_mul]
              have hE0 : f z * R₁ z + g z * R₂ z = 0 := by
                grind [realGaussCramer_conjugate_pde_expansion]
              have hfAt := (hf z hz).differentiableAt
              have hgAt := (hg z hz).differentiableAt
              let E : ℂ → ℂ := fun w => f w * R₁ w + g w * R₂ w
              have hEderivSum :
                  wirtingerZ (fun w => f w * R₁ w + g w * R₂ w) z = 0 := by
                simpa using ((wirtingerZ_congr_of_eventuallyEq (by
                               fun_prop) (differentiableAt_const _) (by
                               filter_upwards [gaussCutPlane_isOpen.mem_nhds hz] with w hw
                               exact (realGaussCramer_conjugate_pde_expansion hT hf hg hODEf hODEg hW w hw))).trans (by simp [wirtingerZ]) : wirtingerZ E z = 0)
              have hleftDeriv : wirtingerZ (fun w => f w * R₁ w) z = deriv f z * R₁ z := by
                rw [wirtingerZ_mul (hfAt.restrictScalars ℝ) hR₁At,
                  show wirtingerZ R₁ z = 0 by
                    dsimp [R₁]
                    let A : ℂ → ℂ := fun w => wirtingerBar (wirtingerBar α) w
                    let B : ℂ → ℂ := fun w => star (p w) * wirtingerBar α w
                    let C : ℂ → ℂ := fun w => star (q w) * α w
                    change wirtingerZ (fun w => A w + B w - C w) z = 0
                    rw [show (fun w => A w + B w - C w) = (fun w => (A + B) w - C w) by
                        rfl, wirtingerZ_sub (hαBarBarAt.add hR₁pAt) hR₁qAt]
                    change wirtingerZ (fun w => A w + B w) z - wirtingerZ C z = 0
                    rw [wirtingerZ_add hαBarBarAt hR₁pAt, show wirtingerZ (fun w => star (p w) * wirtingerBar α w) z = 0 by
                        rw [wirtingerZ_mul hpStarAt hαBarAt, hpStarZ, wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate
                                                          gaussCutPlane_isOpen hαConj hz]
                        simp]
                    simp
                    grind [wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate, gaussCutPlane_isOpen], wirtingerZ_eq_deriv_of_differentiableAt hfAt]
                ring
              have hrightDeriv : wirtingerZ (fun w => g w * R₂ w) z = deriv g z * R₂ z := by
                rw [wirtingerZ_mul (hgAt.restrictScalars ℝ) hR₂At,
                  show wirtingerZ R₂ z = 0 by
                    dsimp [R₂]
                    let A : ℂ → ℂ := fun w => wirtingerBar (wirtingerBar β) w
                    let B : ℂ → ℂ := fun w => star (p w) * wirtingerBar β w
                    let C : ℂ → ℂ := fun w => star (q w) * β w
                    change wirtingerZ (fun w => A w + B w - C w) z = 0
                    rw [show (fun w => A w + B w - C w) = (fun w => (A + B) w - C w) by
                        rfl, wirtingerZ_sub (hβBarBarAt.add hR₂pAt) hR₂qAt]
                    change wirtingerZ (fun w => A w + B w) z - wirtingerZ C z = 0
                    rw [wirtingerZ_add hβBarBarAt hR₂pAt, show wirtingerZ (fun w => star (p w) * wirtingerBar β w) z = 0 by
                        rw [wirtingerZ_mul hpStarAt hβBarAt, hpStarZ, wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate
                                                          gaussCutPlane_isOpen hβConj hz]
                        simp]
                    simp
                    change wirtingerZ A z = 0 at hβBarBarZ
                    rw [hβBarBarZ, show wirtingerZ _ z = 0 by
                        rw [wirtingerZ_mul hqStarAt hβAt, hqStarZ, hβz]
                        simp]
                    simp, wirtingerZ_eq_deriv_of_differentiableAt hgAt]
                ring
              have hleftDerivFun : wirtingerZ (f * R₁) z = _ := hleftDeriv
              have hrightDerivFun : wirtingerZ (g * R₂) z = _ := hrightDeriv
              have hE1 : deriv f z * R₁ z + deriv g z * R₂ z = 0 := by
                change wirtingerZ (fun w => (f * R₁) w + (g * R₂) w) z = 0 at hEderivSum
                rw [wirtingerZ_add
                  (by fun_prop)
                  (by fun_prop)] at hEderivSum
                grind
              have hR₁det : gaussCramerWronskian f g z * R₁ z = 0 := by
                dsimp [gaussCramerWronskian]
                linear_combination deriv g z * hE0 - g z * hE1
              have hR₂det : gaussCramerWronskian f g z * R₂ z = 0 := by
                dsimp [gaussCramerWronskian]
                linear_combination f z * hE1 - deriv f z * hE0
              grind
          constructor
          · intro z hz
            let α  := gaussCramerCoefficient₁ T f g
            let A : ℂ → ℂ := fun w => star (α w)
            have hAanalytic : AnalyticOnNhd ℂ A gaussCutPlane := hconjAnalytic.1
            have hbarbar : wirtingerBar (wirtingerBar α) z =
                star (deriv (deriv A) z) := wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
                                        gaussCutPlane_isOpen hAanalytic hz
            have hbarStar : star (wirtingerBar α z) = deriv A z := by
              rw [wirtingerBar_eq_star_deriv_of_star_differentiableAt
               (hAanalytic z hz).differentiableAt (by rfl)]
              simp
            have hbarbarStar : star (wirtingerBar (wirtingerBar α) z) =
                deriv (deriv A) z := by
              rw [hbarbar]
              simp
            have hnorm : deriv (deriv A) z +
                 ((c : ℂ) - z * ((a : ℂ) + b + 1)) / (z * (1 - z))  * deriv A z -
                 (a : ℂ) * b / (z * (1 - z))  * A z = 0 := by
              have hc := congrArg star (hres z hz).1
              simp only [star_add, star_sub, star_mul, star_zero, star_star] at hc
              grind
            have hden : z * (1 - z) ≠ 0 := by
              have hzReg := gaussCutPlane_subset_regularPlane hz
              exact mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
            let d  := z * (1 - z)
            let m  := (c : ℂ) - z * ((a : ℂ) + b + 1)
            let n  := (a : ℂ) * b
            have hnum : d * deriv (deriv A) z + m * deriv A z - n * A z = 0 := by
              grind
            dsimp [gaussHolomorphicOperator]
            convert hnum using 1
            dsimp [d, m, n, A, α]
            ring_nf
          · intro z hz
            let β  := gaussCramerCoefficient₂ T f g
            let B : ℂ → ℂ := fun w => star (β w)
            have hBanalytic : AnalyticOnNhd ℂ B gaussCutPlane := hconjAnalytic.2
            have hbarbar : wirtingerBar (wirtingerBar β) z =
                star (deriv (deriv B) z) := wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
                                        gaussCutPlane_isOpen hBanalytic hz
            have hbarStar : star (wirtingerBar β z) = deriv B z := by
              rw [wirtingerBar_eq_star_deriv_of_star_differentiableAt
               (hBanalytic z hz).differentiableAt (by rfl)]
              simp
            have hbarbarStar : star (wirtingerBar (wirtingerBar β) z) =
                deriv (deriv B) z := by
              rw [hbarbar]
              simp
            have hnorm : deriv (deriv B) z +
                 ((c : ℂ) - z * ((a : ℂ) + b + 1)) / (z * (1 - z))  * deriv B z -
                 (a : ℂ) * b / (z * (1 - z))  * B z = 0 := by
              have hc := congrArg star (hres z hz).2
              simp only [star_add, star_sub, star_mul, star_zero, star_star] at hc
              grind
            have hden : z * (1 - z) ≠ 0 := by
              have hzReg := gaussCutPlane_subset_regularPlane hz
              exact mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
            let d  := z * (1 - z)
            let m  := (c : ℂ) - z * ((a : ℂ) + b + 1)
            let n  := (a : ℂ) * b
            have hnum : d * deriv (deriv B) z + m * deriv B z - n * B z = 0 := by
              grind
            dsimp [gaussHolomorphicOperator]
            convert hnum using 1
            dsimp [d, m, n, B, β]
            ring_nf
      obtain ⟨u, hu, _⟩ := gauss_two_solution_span_unique a b hf.differentiableOn hg.differentiableOn hODEf hODEg (fun z => hW z) hconjAnalytic.1.differentiableOn hconjODE.1
      obtain ⟨v, hv, _⟩ := gauss_two_solution_span_unique a b hf.differentiableOn hg.differentiableOn hODEf hODEg (fun z => hW z) hconjAnalytic.2.differentiableOn hconjODE.2
      refine ⟨u, v, ?_⟩
      grind)
  let m₁₁  := star u.1
  let m₁₂  := star u.2
  let m₂₁  := star v.1
  let m₂₂  := star v.2
  let α  := m₁₁.re
  let δ  := m₂₂.re
  let β  := (m₂₁ + star m₁₂) / 2
  let Q : ℂ → ℂ → ℂ := fun x y =>
    m₁₁ * x * star x + m₁₂ * x * star y +
      m₂₁ * y * star x + m₂₂ * y * star y
  have hsymmetrize x y :
      x * star ((α : ℂ) * x + β * y) +
          y * star (star β * x + (δ : ℂ) * y) =
        (Q x y + star (Q x y)) / 2 := by
    rw [show α = (m₁₁ + star m₁₁) / 2 by
        dsimp [α]
        rw [Complex.add_conj]
        norm_num, show δ = (m₂₂ + star m₂₂) / 2 by
        dsimp [δ]
        rw [Complex.add_conj]
        norm_num, show star β = (m₁₂ + star m₂₁) / 2 by
        simp [β]
        ring]
    simp [Q, β, star_mul]
    ring_nf
  refine ⟨α, δ, β, ?_⟩
  intro z hz
  have hC₁ : gaussCramerCoefficient₁ T f g z =
      m₁₁ * star (f z) + m₁₂ * star (g z) := by
    have h := congrArg star (hcoords z hz).1
    calc
      _ =
          star (star (gaussCramerCoefficient₁ T f g z)) := by simp
      _ = star (u.1 * f z + u.2 * g z) := by assumption
      _ = _ := by
        rw [star_add, star_mul, star_mul]
        ring
  have hC₂ : gaussCramerCoefficient₂ T f g z =
      m₂₁ * star (f z) + m₂₂ * star (g z) := by
    have h := congrArg star (hcoords z hz).2
    calc
      _ =
          star (star (gaussCramerCoefficient₂ T f g z)) := by simp
      _ = star (v.1 * f z + v.2 * g z) := by assumption
      _ = _ := by
        rw [star_add, star_mul, star_mul]
        ring
  have hrec := (realGaussCramer_reconstruct (T := T) (hW z hz)).1
  have hQreal : Q (f z) (g z) = star (Q (f z) (g z)) := by
    calc
      _ = star (T z : ℂ) := (show  T z  = Q (f z) (g z) by grind).symm.trans (by simp)
      _ = star (Q (f z) (g z)) := by grind
  grind

omit hT hf hg

include hz in
/-- The principal power changes by its positive-side monodromy factor in the upper half-plane. -/
theorem complexCpow_eq_exp_log_neg_phase_upper :
      z ^ r = Complex.exp (Complex.log (-z) * r) *
      Complex.exp (Real.pi * Complex.I * r) := by
  rw [Complex.cpow_def_of_ne_zero (by
      intro h
      simp_all) r, show Complex.log z = Complex.log (-z) + Real.pi * Complex.I by
      apply Complex.ext
      · simp [Complex.log_re]
      simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz],
    add_mul, Complex.exp_add]

/-- The principal power changes by its negative-side monodromy factor in the lower half-plane. -/
theorem complexCpow_eq_exp_log_neg_phase_lower (hz : z.im < 0) :
      z ^ r = Complex.exp (Complex.log (-z) * r) *
      Complex.exp (-Real.pi * Complex.I * r) := by
  rw [Complex.cpow_def_of_ne_zero (by
      intro h
      simp_all) r, show Complex.log z = Complex.log (-z) - Real.pi * Complex.I by
      apply Complex.ext
      · simp [Complex.log_re]
      simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz],
    sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  ring_nf

/-- A fixed disk crossing the negative real cut but staying inside the unit disk. -/
def gaussNegativeCrossingDisk : Set ℂ := Metric.ball (-1 / 2 : ℂ) (1 / 4 : ℝ)

theorem gaussNegativeCrossingDisk_isOpen : IsOpen gaussNegativeCrossingDisk := Metric.isOpen_ball

theorem gaussNegativeCrossingDisk_real_bounds (hz : z ∈ gaussNegativeCrossingDisk) :
    -(3 / 4) < z.re ∧ z.re < -(1 / 4) := by
  have hdist : ‖z + (1 / 2)‖ <  1 / 4  := by
    change dist z (_ / 2 : ℂ) < (1 / 4 : ℝ) at hz
    have hnorm : ‖z - (-1 / 2 : ℂ)‖ < (1 / 4 : ℝ) := by
      simpa [dist_eq_norm] using hz
    grind
  have habs' := (Complex.abs_re_le_norm _).trans_lt hdist
  have habs : |z.re + 1 / 2| <  1 / 4  := by
    simpa using habs'
  grind

theorem gaussNegativeCrossingDisk_subset_gaussSlitPlane :
    gaussNegativeCrossingDisk ⊆ gaussSlitPlane := fun z hz => Or.inr ((gaussNegativeCrossingDisk_real_bounds hz).2.trans (by norm_num))

theorem neg_gaussNegativeCrossingDisk_subset_slitPlane :
    ∀ z ∈ gaussNegativeCrossingDisk, -z ∈ Complex.slitPlane := by
  grind [Complex.mem_slitPlane_iff, gaussNegativeCrossingDisk_real_bounds, Complex.neg_re]

/-- The local logarithm branch used to cross the negative axis, with argument in `(0,2π)`.
It is holomorphic on the whole crossing disk because `-z` stays in the right half-plane. -/
def gaussNegativeCrossingSecond
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (-z) * (1 - c)) *
    Complex.exp ((Real.pi : ℂ) * Complex.I * (1 - c)) *
      H (a - c + 1) (b - c + 1) (2 - c) z

/-- The local continuation of the zero-basis Wronskian formula across the negative cut. -/
def gaussNegativeCrossingWronskianModel
    (a b c : ℂ) (z : ℂ) : ℂ :=
  (1 - c) * Complex.exp (Complex.log (-z) * (-c)) *
    Complex.exp ((Real.pi : ℂ) * Complex.I * (-c)) *
      Complex.exp (Complex.log (1 - z) * (c - a - b - 1))

include hH in
theorem gaussNegativeCrossingSecond_analyticOnNhd (a b : ℂ) {c : ℂ} (hc : ∀ n : ℤ, c ≠ n) :
    AnalyticOnNhd ℂ (gaussNegativeCrossingSecond H a b c)
      gaussNegativeCrossingDisk := by
  have hqD := ((hH (a - c + 1) (b - c + 1) _ (two_sub_parameter_ne_nat_neg _ hc)).1.analyticOnNhd ((isOpen_compl_singleton.preimage Complex.continuous_im).union
                                                                                            (isOpen_Iio.preimage Complex.continuous_re))).mono gaussNegativeCrossingDisk_subset_gaussSlitPlane
  have hNeg : AnalyticOnNhd ℂ (fun z : ℂ => -z) gaussNegativeCrossingDisk := by
    fun_prop
  have hexponent : AnalyticOnNhd ℂ
      (fun z : ℂ => _ * (1 - c)) gaussNegativeCrossingDisk :=
    (hNeg.clog (neg_gaussNegativeCrossingDisk_subset_slitPlane)).mul analyticOnNhd_const
  have hexp  := hexponent.cexp
  change AnalyticOnNhd ℂ
    (fun z => _ *
        H _ _ (2 - c) z) gaussNegativeCrossingDisk
  fun_prop

def gaussNegativeCrossingUpper : Set ℂ :=
  gaussNegativeCrossingDisk ∩ {z | 0 < z.im}

theorem gaussNegativeCrossingUpper_isOpen : IsOpen gaussNegativeCrossingUpper := by
  apply gaussNegativeCrossingDisk_isOpen.inter
  exact isOpen_Ioi.preimage Complex.continuous_im

include hz in
/-- The local second basis agrees with the principal zero basis in the upper half of the disk. -/
theorem gaussNegativeCrossingSecond_eq_gaussFPlus_of_im_pos {a b c : ℂ} :
    gaussNegativeCrossingSecond H a b c z = gaussFPlus H a b c z := by
  simp [gaussNegativeCrossingSecond, gaussFPlus, ← complexCpow_eq_exp_log_neg_phase_upper hz]

/-- A nonintegral real exponent has nontrivial monodromy around a puncture. -/
theorem realMonodromyPhase_ne_one_of_not_int (t : ℝ)
    (ht : ∀ n : ℤ, t ≠ n) :
    Complex.exp ( 2 * Real.pi * Complex.I  * t) ≠ 1 := by
  intro hphase
  rw [Complex.exp_eq_one_iff] at hphase
  obtain ⟨n, hn⟩ := hphase
  have hbase :  2 * Real.pi * Complex.I  ≠ 0 := by
    simp
  have harg :
       2 * Real.pi * Complex.I  * t =
         2 * Real.pi * Complex.I  * n := by
    grind
  have htn  := mul_left_cancel₀ hbase harg
  exact ht n (by exact_mod_cast htn)

def gaussNegativeCrossingCenter : ℂ := -1 / 2

def gaussNegativeCrossingUpperSet : Set ℂ :=
  gaussNegativeCrossingDisk ∩ {z : ℂ | 0 < z.im}

theorem gaussNegativeCrossingPhase_star :
    star (Complex.exp ( 2 * Real.pi * Complex.I  * (1 - c))) =
      Complex.exp (-( 2 * Real.pi * Complex.I  * (1 - c))) := by
  simp [← Complex.exp_conj, map_ofNat]

theorem crossing_functions_match_jets_of_eqOn {S : Set ℂ} (hS : IsOpen S) (hz : z ∈ closure S) {F G : ℂ → ℂ} (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) (hFdiff : ∀ w ∈ S, DifferentiableAt ℝ F w) (hGdiff : ∀ w ∈ S, DifferentiableAt ℝ G w) (hEq : ∀ w ∈ S, F w = G w) :
    F z = G z ∧ wirtingerZ F z = wirtingerZ G z := by
  have hfreq := mem_closure_iff_frequently.mp hz
  have hvalue := tendsto_nhds_unique_of_frequently_eq
    hF.continuousAt.tendsto hG.continuousAt.tendsto (hfreq.mono hEq)
  have hderiv := tendsto_nhds_unique_of_frequently_eq
    (differentiableAt_wirtingerZ_of_contDiffAt_two hF).continuousAt.tendsto (differentiableAt_wirtingerZ_of_contDiffAt_two hG).continuousAt.tendsto (hfreq.mono fun w hw => wirtingerZ_congr_of_eventuallyEq (by fun_prop) (by fun_prop) (by
                                                                                                                                                                          filter_upwards [hS.mem_nhds hw] with v hv
                                                                                                                                                                          grind))
  grind

include hT hH hc in
/-- The canonical Hermitian tensor of a real Gauss solution has no off-diagonal term. The
negative-cut crossing compares its two local representatives at the seam, including their value
and first `∂z` jet; a nonzero Wronskian then removes the off-diagonal entries. -/
theorem realGaussSolution_canonical_hermitian_offDiagonal_zero :
    ∃ α δ : ℝ, ∃ β ,
      (∀ z ∈ gaussCutPlane,
         T z  =
          gaussFMinus H a b c z *
              star (α * gaussFMinus H a b c z +
                β * gaussFPlus H a b c z) +
            gaussFPlus H a b c z *
              star (star β * gaussFMinus H a b c z +
                δ * gaussFPlus H a b c z)) ∧
      β = 0 := by
  obtain ⟨α, δ, β, hrep⟩ :=
    (show ∃ α δ : ℝ, ∃ β : ℂ, ∀ z ∈ gaussCutPlane, (T z : ℂ) = gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z * star ((α : ℂ) * gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z + β * gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z) + gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z * star (star β * gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z + (δ : ℂ) * gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z) by
      have hzero := gauss_local_basis_zero (c := (c : ℂ)) (a : ℂ) hH (b : ℂ) (by
          intro n hn
          apply hc n
          exact_mod_cast hn)
      exact realGaussCramer_hermitian_representation hT (hzero.1.analyticOnNhd gaussCutPlane_isOpen) (hzero.2.1.analyticOnNhd gaussCutPlane_isOpen) (by grind) (by grind) (by
          intro z hz
          have hzreg := gaussCutPlane_subset_regularPlane hz
          have hzpow : z ^ (-(c : ℂ)) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (Or.inl hzreg.1)
          have hwpow : ((1 : ℂ) - z) ^
              ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (Or.inl (by
              intro he
              apply hzreg.2
              grind))
          have hcoeff : (1 : ℂ) - c ≠ 0 := by
            intro he
            apply hc 1
            exact_mod_cast (sub_eq_zero.mp he).symm
          have hWr := (hzero.2.2.1 z hz).2.2
          change gaussFMinus H _ _ _ z *
              deriv _ z -
            deriv _ z *
              gaussFPlus H _ _ _ z ≠ 0
          grind))
  have hcC (n : ℤ) : c ≠ (n : ℂ) := by
    intro hn
    apply hc n
    exact_mod_cast hn
  let f  := gaussFMinus H a b c
  let g  := gaussNegativeCrossingSecond H a (b : ℂ) (c : ℂ)
  let F : ℂ → ℂ := fun z => (T z : ℂ)
  have hf : AnalyticOnNhd ℂ f gaussNegativeCrossingDisk := ((hH _ _ _ (by
                                                   intro n hn
                                                   apply hcC (-(n : ℤ))
                                                   exact hn.trans (by simp))).1.analyticOnNhd ((isOpen_compl_singleton.preimage Complex.continuous_im).union
                                                                                          (isOpen_Iio.preimage Complex.continuous_re))).mono (gaussNegativeCrossingDisk_subset_gaussSlitPlane)
  have hg : AnalyticOnNhd ℂ g gaussNegativeCrossingDisk := by
    simpa using gaussNegativeCrossingSecond_analyticOnNhd hH _ _ hcC
  have hFcont : ∀ z ∈ gaussNegativeCrossingDisk, ContDiffAt ℝ 2 F z := by
    intro z hz
    have hzReg := (show gaussNegativeCrossingDisk ⊆ gaussRegularPlane by
        intro z hz
        have hx := gaussNegativeCrossingDisk_real_bounds hz
        constructor
        · intro he
          have hre : z.re = 0 := by rw [he]; simp
          linarith
        · intro he
          have hre : z.re = 1 := by rw [he]; simp
          linarith) hz
    have hTAt := (hT.1 z hzReg).contDiffAt
      (gaussRegularPlane_isOpen.mem_nhds hzReg)
    change ContDiffAt ℝ 2 (fun w => Complex.ofRealCLM _) z
    fun_prop
  let phase  :=
    Complex.exp ((2 * Real.pi * Complex.I) * (1 - c))
  have hphaseNe : phase ≠ 1 := by
    simpa using (show Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((1 - c : ℝ) : ℂ)) ≠ 1 by
        apply realMonodromyPhase_ne_one_of_not_int
        intro n hn
        apply hc (1 - n)
        grind)
  have hphaseUnit : star phase * phase = 1 := by
    simp [phase, gaussNegativeCrossingPhase_star, ← Complex.exp_add]
  have hphaseStar  := eq_inv_of_mul_eq_one_left hphaseUnit
  have hphaseInvStar : star (phase⁻¹) = phase := by
    simp_all
  let Qup  := hermitianQuadraticTensor f g
    α (star β) β δ
  let Bdown  := star β * phase
  let Cdown  := β * phase⁻¹
  let Qdown  := hermitianQuadraticTensor f g
    α Bdown Cdown δ
  have hQupAt : ∀ z ∈ gaussNegativeCrossingDisk, ContDiffAt ℝ 2 Qup z := by
    intro z hz
    apply hermitianQuadraticTensor_contDiffAt_two <;> assumption
  have hQdownAt : ∀ z ∈ gaussNegativeCrossingDisk, ContDiffAt ℝ 2 Qdown z := by
    intro z hz
    apply hermitianQuadraticTensor_contDiffAt_two <;> assumption
  have hcenter : gaussNegativeCrossingCenter ∈ gaussNegativeCrossingDisk := by
    norm_num [gaussNegativeCrossingDisk, gaussNegativeCrossingCenter]
  have hcenterC2  := hFcont _ hcenter
  have hJetsUp := crossing_functions_match_jets_of_eqOn
    (show IsOpen gaussNegativeCrossingUpperSet from gaussNegativeCrossingDisk_isOpen.inter (isOpen_Ioi.preimage Complex.continuous_im)) (show gaussNegativeCrossingCenter ∈ closure gaussNegativeCrossingUpperSet by
      apply mem_closure_iff_nhds.mpr
      intro s hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      let r  := min (ε / 2) (1 / 8)
      have hr : 0 < r := lt_min (by linarith) (by norm_num)
      let w  := gaussNegativeCrossingCenter + r * Complex.I
      exact ⟨w, hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          calc
            _ = ‖r * Complex.I‖ := by grind
            _ < ε := Eq.trans_lt (by simp [abs_of_pos hr]) (lt_of_le_of_lt (min_le_left _ _) (by linarith) : r < ε)), ⟨by
          change dist w gaussNegativeCrossingCenter < (1 / 4 : ℝ)
          rw [dist_eq_norm]
          calc
            _ = ‖r * Complex.I‖ := by grind
            _ < _ := Eq.trans_lt (by simp [abs_of_pos hr]) (lt_of_le_of_lt (min_le_right _ _) (by norm_num) : r < (1 / 4 : ℝ)), by simp_all [w, gaussNegativeCrossingCenter]⟩⟩)
    hcenterC2 (by fun_prop) (fun z hz => (hFcont z hz.1).differentiableAt (by norm_num)) (fun z hz => (hQupAt z hz.1).differentiableAt (by norm_num)) (by
      intro z hz
      have hrepz := hrep z (Or.inl (ne_of_gt hz.2))
      change F z = _ at hrepz
      exact hrepz.trans (by
              dsimp [Qup, f, g, hermitianQuadraticTensor]
              rw [gaussNegativeCrossingSecond_eq_gaussFPlus_of_im_pos hz.2]
              simp
              ring_nf))
  have hJetsDown := crossing_functions_match_jets_of_eqOn
    (gaussNegativeCrossingDisk_isOpen.inter (isOpen_Iio.preimage Complex.continuous_im)) (show gaussNegativeCrossingCenter ∈ closure (gaussNegativeCrossingDisk ∩ {z : ℂ | z.im < 0}) by
      apply mem_closure_iff_nhds.mpr
      intro s hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      let r  := min (ε / 2) (1 / 8)
      have hr : 0 < r := lt_min (by linarith) (by norm_num)
      let w  := gaussNegativeCrossingCenter - r * Complex.I
      exact ⟨w, hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          calc
            _ = ‖-(r * Complex.I)‖ := by grind
            _ < ε := Eq.trans_lt (by simp [abs_of_pos hr]) (lt_of_le_of_lt (min_le_left _ _) (by linarith) : r < ε)), ⟨by
          change dist w gaussNegativeCrossingCenter < (1 / 4 : ℝ)
          rw [dist_eq_norm]
          calc
            _ = ‖-(r * Complex.I)‖ := by grind
            _ < _ := Eq.trans_lt (by simp [abs_of_pos hr]) (lt_of_le_of_lt (min_le_right _ _) (by norm_num) : r < (1 / 4 : ℝ)), by simp_all [w, gaussNegativeCrossingCenter]⟩⟩)
    hcenterC2 (by fun_prop) (fun z hz => (hFcont z hz.1).differentiableAt (by norm_num)) (fun z hz => (hQdownAt z hz.1).differentiableAt (by norm_num)) (by
      intro z hz
      have htrans : gaussNegativeCrossingSecond H (a : ℂ) (b : ℂ) (c : ℂ) z = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (1 - (c : ℂ))) * gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z := by
          dsimp [gaussNegativeCrossingSecond, gaussFPlus]
          rw [complexCpow_eq_exp_log_neg_phase_lower hz.2]
          have hphase : Complex.exp ( 2 * Real.pi * Complex.I  * (1 - (c : ℂ))) *
              Complex.exp (-Real.pi * Complex.I * (1 - (c : ℂ))) =
              Complex.exp (Real.pi * Complex.I * (1 - (c : ℂ))) := by
            rw [← Complex.exp_add]
            ring_nf
          grind
      exact (hrep z (Or.inl (ne_of_lt hz.2))).trans (by
              dsimp [Qdown, Bdown, Cdown, f, g, hermitianQuadraticTensor]
              rw [show gaussFPlus H a b c z =
          phase⁻¹ * g z by grind]
              simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
              rw [show (starRingEnd ℂ) _ = phase from hphaseInvStar]
              grind))
  have hOffDiag := hermitianOffDiagonal_eq_zero_of_value_and_z_derivative (deriv g gaussNegativeCrossingCenter) (Bdown - star β) (f gaussNegativeCrossingCenter) (g gaussNegativeCrossingCenter) (deriv f gaussNegativeCrossingCenter) (Cdown - β) (by
      have h := (show ∀ z ∈ gaussNegativeCrossingDisk, gaussCramerWronskian (gaussFMinus H a b c) (gaussNegativeCrossingSecond H a b c) z ≠ 0 by
          intro z hz
          rw [(show ∀ z ∈ gaussNegativeCrossingDisk, gaussCramerWronskian (gaussFMinus H a b c) (gaussNegativeCrossingSecond H a b c) z = gaussNegativeCrossingWronskianModel a b c z by
              let W : ℂ → ℂ := fun z =>
                gaussCramerWronskian (gaussFMinus H a b c)
                  (gaussNegativeCrossingSecond H a b c) z
              have hF : AnalyticOnNhd ℂ (gaussFMinus H a b c) gaussNegativeCrossingDisk := by
                assumption
              have hG  :=
                gaussNegativeCrossingSecond_analyticOnNhd hH a b hcC
              have hF₁ : AnalyticOnNhd ℂ (deriv (gaussFMinus H a b c))
                  gaussNegativeCrossingDisk := hF.deriv
              have hG₁ : AnalyticOnNhd ℂ (deriv (gaussNegativeCrossingSecond H a b c))
                  gaussNegativeCrossingDisk := hG.deriv
              have hW : AnalyticOnNhd ℂ W gaussNegativeCrossingDisk := by
                fun_prop [gaussCramerWronskian]
              have hUpper : ∀ z ∈ gaussNegativeCrossingUpper, W z =
                  gaussNegativeCrossingWronskianModel a b c z := by
                intro z hz
                have hEqOn : Set.EqOn (gaussNegativeCrossingSecond H a b c)
                    (gaussFPlus H a b c) gaussNegativeCrossingUpper := by
                  intro w hw
                  simp [gaussNegativeCrossingSecond, gaussFPlus, ← complexCpow_eq_exp_log_neg_phase_upper hw.2]
                change gaussFMinus H a b c z *
                    deriv _ z -
                  deriv _ z * gaussNegativeCrossingSecond H a b c z =
                  _
                rw [hEqOn hz, hEqOn.deriv gaussNegativeCrossingUpper_isOpen hz, ((gauss_local_basis_zero a hH b hcC).2.2.1 z (Or.inl (ne_of_gt hz.2))).2.2, complexCpow_eq_exp_log_neg_phase_upper hz.2, Complex.cpow_def_of_ne_zero (by
                    intro h
                    have hre := congrArg Complex.re h
                    have hre' : 1 - z.re = 0 := by assumption
                    have hzre := (gaussNegativeCrossingDisk_real_bounds hz.1).2
                    linarith) _, gaussNegativeCrossingWronskianModel]
                ring
              have hbase : (-1 / 2) + (1 / 8 : ℝ) * Complex.I ∈
                  gaussNegativeCrossingUpper := by
                constructor
                · norm_num [gaussNegativeCrossingDisk]
                simp
              exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hW (by
                  change AnalyticOnNhd ℂ
                    (fun z => _ *
                        _)
                    gaussNegativeCrossingDisk
                  have h₁ : AnalyticOnNhd ℂ
                      (fun z => Complex.exp (_ * (-c))) gaussNegativeCrossingDisk :=
                    (((show AnalyticOnNhd ℂ _ gaussNegativeCrossingDisk by fun_prop).clog neg_gaussNegativeCrossingDisk_subset_slitPlane).mul analyticOnNhd_const).cexp
                  have h₃ : AnalyticOnNhd ℂ
                      (fun z => Complex.exp (_ * (c - a - b - 1)))
                      gaussNegativeCrossingDisk := (((show AnalyticOnNhd ℂ _ gaussNegativeCrossingDisk by fun_prop).clog (show ∀ z ∈ gaussNegativeCrossingDisk, 1 - z ∈ Complex.slitPlane by
                      grind [Complex.mem_slitPlane_iff, gaussNegativeCrossingDisk_real_bounds, Complex.sub_re, Complex.one_re])).mul analyticOnNhd_const).cexp
                  fun_prop) (convex_ball (-1 / 2 : ℂ) (1 / 4 : ℝ)).isPreconnected hbase.1 (by
                  filter_upwards [gaussNegativeCrossingUpper_isOpen.mem_nhds hbase] with z hz
                  grind))) z hz]
          have hc1 : (1 : ℂ) - c ≠ 0 := by
            intro h
            apply hcC 1
            grind
          unfold gaussNegativeCrossingWronskianModel
          simp_all) gaussNegativeCrossingCenter hcenter
      assumption) (by
      grind [star_sub, star_mul, star_star]) (by
      have hvalue := hJetsDown.1.symm.trans hJetsUp.1
      change (α : ℂ) * f gaussNegativeCrossingCenter * star _ +
          Bdown * f gaussNegativeCrossingCenter * star _ +
          Cdown * g gaussNegativeCrossingCenter * star _ +
          (δ : ℂ) * g gaussNegativeCrossingCenter * star _ =
        (α : ℂ) * f gaussNegativeCrossingCenter * star _ +
          star β * f gaussNegativeCrossingCenter * star _ +
          β * g gaussNegativeCrossingCenter * star _ +
          (δ : ℂ) * g gaussNegativeCrossingCenter * star _ at hvalue
      grind) (by
      have hderiv := hJetsDown.2.symm.trans hJetsUp.2
      rw [hermitianQuadraticTensor_wirtingerZ hg α Bdown hcenter hf Cdown δ,
        hermitianQuadraticTensor_wirtingerZ hg α _ hcenter hf β δ] at hderiv
      change (α : ℂ) * deriv f gaussNegativeCrossingCenter *
          star _ +
          Bdown * deriv f gaussNegativeCrossingCenter * star _ +
          Cdown * deriv g gaussNegativeCrossingCenter * star _ +
          (δ : ℂ) * deriv g gaussNegativeCrossingCenter *
            star _ =
        (α : ℂ) * deriv f gaussNegativeCrossingCenter *
          star _ +
          star β * deriv f gaussNegativeCrossingCenter * star _ +
          β * deriv g gaussNegativeCrossingCenter * star _ +
          (δ : ℂ) * deriv g gaussNegativeCrossingCenter *
            star _ at hderiv
      grind)
  have hphaseInvNe : phase⁻¹ ≠ 1 := by
    grind
  exact ⟨α, δ, β, hrep, by grind⟩

/-- Pulling a real differentiable map back by `z ↦ 1-z` negates its `∂z` derivative. -/
theorem wirtingerZ_reflection (hf : DifferentiableAt ℝ f (1 - z)) :
    wirtingerZ (fun w => f (1 - w)) z = -wirtingerZ f (1 - z) := by
  rw [wirtingerZ, wirtingerZ, show fderiv ℝ .. =
      (fderiv ℝ ..).comp (-ContinuousLinearMap.id ℝ ℂ) by exact (hf.hasFDerivAt.comp z (by
                                                               convert  (show HasDerivAt (fun w  => 1 - w) (-1) z by exact (hasDerivAt_id z).const_sub _).hasFDerivAt.restrictScalars ℝ  using 1
                                                               ext w
                                                               simp)).fderiv]
  grind [ContinuousLinearMap.id_apply]

/-- The second `∂z` derivative is invariant under reflection on an open domain stable
under `z ↦ 1-z`. -/
theorem wirtingerZ_second_reflection {U : Set ℂ} (hU : IsOpen U) (hreflect : ∀ w ∈ U, 1 - w ∈ U) (hf : ContDiffOn ℝ 2 f U) (hz : z ∈ U) (hz' : 1 - z ∈ U) :
    wirtingerZ (fun w => wirtingerZ (fun v => f (1 - v)) w) z =
      wirtingerZ (fun w => wirtingerZ f w) (1 - z) := by
  have hAt  :=
    hf _ hz' |>.contDiffAt (hU.mem_nhds hz')
  have hcomp : ContDiffAt ℝ 2 (fun w => f _) z := hAt.comp z (by fun_prop)
  have hleft  :=
    differentiableAt_wirtingerZ_of_contDiffAt_two hcomp
  have hG  :=
    differentiableAt_wirtingerZ_of_contDiffAt_two hAt
  have hGcomp : DifferentiableAt ℝ (fun w => wirtingerZ ..) z :=
    hG.comp z ((differentiableAt_const _).sub differentiableAt_id)
  have hright : DifferentiableAt ℝ
      (fun w => -wirtingerZ ..) z := hGcomp.neg
  have hfirst := wirtingerZ_congr_of_eventuallyEq hleft hright (by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact wirtingerZ_reflection
        (((hf _ (hreflect w hw)).contDiffAt
          (hU.mem_nhds (hreflect w hw))).differentiableAt (by norm_num)))
  have hminus := wirtingerZ_reflection hG
  have hsub := wirtingerZ_sub (differentiableAt_const (0 : ℂ)) hGcomp
  simp_all [wirtingerZ]

include hT in
/-- Reflection preserves the real-solution condition `IsRealGaussSolution` after
changing `c` to `1 + a + b - c`. -/
theorem realGaussSolution_reflection :
    IsRealGaussSolution a b (1 + a + b - c)  fun z => T (1 - z)  := by
  have hregMap : ∀ z _, _ :=
    fun z =>  show ∀ (hz : z ∈ gaussRegularPlane), 1 - z ∈ gaussRegularPlane by
      intro hz
      change _ ∧ _ at hz
      change _ ∧ _
      grind 
  have hF : ContDiffOn ℝ 2 (fun z =>  T z  : ℂ → ℂ) gaussRegularPlane := by
    intro z hz
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hT.1 z hz).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hz)) |>.contDiffWithinAt
  refine ⟨by
      intro z hz
      exact (((hT.1 _ (hregMap z hz)).contDiffAt
    (gaussRegularPlane_isOpen.mem_nhds (hregMap z hz))).comp z (by fun_prop)).contDiffWithinAt, ?_⟩
  intro z hz
  have hz' := hregMap z hz
  have hsecond := wirtingerZ_second_reflection gaussRegularPlane_isOpen
    hregMap hF hz hz'
  have hfirst := wirtingerZ_reflection
    (((hF _ hz').contDiffAt
      (gaussRegularPlane_isOpen.mem_nhds hz')).differentiableAt (by norm_num))
  have hPDE := hT.2 _ hz'
  have hcoef : (c : ℂ) - (1 - z) * ((a : ℂ) + b + 1) =
      -(((1 + a + b - c : ℝ) : ℂ) - z * ((a : ℂ) + b + 1)) := by
    push_cast
    ring
  grind

/-- The product of a complex number and its conjugate is its complex norm square. -/
theorem complex_mul_star_eq_normSq :
    z * star z =  Complex.normSq z  := by
  calc
    z * star z = (‖z‖ ^ 2 : ℝ) := by
      simpa using Complex.mul_conj' z
    _ = (Complex.normSq z : ℂ) := by rw [Complex.normSq_eq_norm_sq]

/-- Reflection identifies the shifted zero basis with the one basis. -/
theorem gaussFPlus_reflection_eq_gaussGPlus {a b c : ℂ} :
    gaussFPlus H a b (1 + a + b - c) (1 - z) = gaussGPlus H a b c z := by
  simp only [gaussFPlus, gaussGPlus, show 1 - (1 + a + b - c) = c - a - b by ring, show a - (1 + a + b - c) + 1 = c - b by ring, show b - (1 + a + b - c) + 1 = c - a by ring, show 2 - (1 + a + b - c) = 1 + c - a - b by ring]

include hT hH hc

/-- A reflected real solution has a diagonal Hermitian representation in the one basis, and
comparison with its zero-basis representation forces the undivided coefficient constraint. -/
theorem realGaussSolution_canonical_diagonal_constraint (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∃ α δ ,
      (∀ z ∈ gaussCutPlane,
        T z = α * ‖gaussFMinus H a b c z‖ ^ 2 +
          δ * ‖gaussFPlus H a b c z‖ ^ 2) ∧
      gaussK₁ a b c * α + gaussK₂ a b c * δ = 0 := by
  obtain ⟨α, δ, β, hrep, hβ⟩ :=
    realGaussSolution_canonical_hermitian_offDiagonal_zero hH hT hc
  let c₁  := 1 + a + b - c
  have hc₁ : ∀ n : ℤ, c₁ ≠ (n : ℝ) := by
    intro n hn
    apply hδ (1 - n)
    grind
  let T₁ : ℂ → ℝ := fun z => T (1 - z)
  have hT₁ : IsRealGaussSolution a b c₁ T₁ := by
    grind [realGaussSolution_reflection]
  obtain ⟨α₁, δ₁, β₁, hrep₁, hβ₁⟩ :=
    realGaussSolution_canonical_hermitian_offDiagonal_zero hH hT₁ hc₁
  let u  := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v : ℝ := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w : ℝ := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x : ℝ := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  let A : ℝ := α * u ^ 2 + δ * w ^ 2
  let B : ℝ := α * u * v + δ * w * x
  let D : ℝ := α * v ^ 2 + δ * x ^ 2
  have hδcast : ((c - a - b : ℝ) : ℂ) = (c : ℂ) - (a : ℂ) - (b : ℂ) := by
    simp
  have hnegδcast : ((a + b - c : ℝ) : ℂ) = (a : ℂ) + (b : ℂ) - (c : ℂ) := by
    simp
  have hcaCast : ((c - a : ℝ) : ℂ) = (c : ℂ) - (a : ℂ) := by simp
  have hcbCast : ((c - b : ℝ) : ℂ) = (c : ℂ) - (b : ℂ) := by simp
  have h2cCast : ((2 - c : ℝ) : ℂ) = (2 : ℂ) - (c : ℂ) := by simp
  have h1aCast : ((1 - a : ℝ) : ℂ) = (1 : ℂ) - (a : ℂ) := by simp
  have h1bCast : ((1 - b : ℝ) : ℂ) = (1 : ℂ) - (b : ℂ) := by simp
  have hac1Cast : ((a - c + 1 : ℝ) : ℂ) = (a : ℂ) - (c : ℂ) + 1 := by simp
  have hbc1Cast : ((b - c + 1 : ℝ) : ℂ) = (b : ℂ) - (c : ℂ) + 1 := by simp
  have hU : Complex.Gamma (c : ℂ) * Complex.Gamma ((c : ℂ) - (a : ℂ) - (b : ℂ)) *
      (Complex.Gamma ((c : ℂ) - (a : ℂ)))⁻¹ *
        (Complex.Gamma ((c : ℂ) - (b : ℂ)))⁻¹ = (u : ℂ) := by
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hV : Complex.Gamma (c : ℂ) * Complex.Gamma ((a : ℂ) + (b : ℂ) - (c : ℂ)) *
      (Complex.Gamma (a : ℂ))⁻¹ * (Complex.Gamma (b : ℂ))⁻¹ = (v : ℂ) := by
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hW : Complex.Gamma (2 - (c : ℂ)) *
      Complex.Gamma ((c : ℂ) - (a : ℂ) - (b : ℂ)) *
        (Complex.Gamma (1 - (a : ℂ)))⁻¹ * (Complex.Gamma (1 - (b : ℂ)))⁻¹ =
      (w : ℂ) := by
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hX : Complex.Gamma (2 - (c : ℂ)) *
      Complex.Gamma ((a : ℂ) + (b : ℂ) - (c : ℂ)) *
        (Complex.Gamma ((a : ℂ) - (c : ℂ) + 1))⁻¹ *
          (Complex.Gamma ((b : ℂ) - (c : ℂ) + 1))⁻¹ = (x : ℂ) := by
    grind [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hcC : ∀ n : ℤ, (c : ℂ) ≠ (n : ℂ) := by
    intro n hn
    apply hc n
    exact_mod_cast hn
  have hδC : ∀ n : ℤ, (c : ℂ) - (a : ℂ) - (b : ℂ) ≠ (n : ℂ) := by
    intro n hn
    apply hδ n
    have hn' : ((c - a - b : ℝ) : ℂ) = (n : ℂ) := by
      grind
    exact_mod_cast hn'
  have hminusConn := gauss_connection_minus hH hcC hδC
  have hplusConn := gauss_connection_plus hH hcC hδC
  have hlocal := gauss_local_basis_one (a : ℂ) hH (b : ℂ) hδC
  have hGminus : AnalyticOnNhd ℂ (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ)) gaussCutPlane :=
    hlocal.1.analyticOnNhd gaussCutPlane_isOpen
  have hGplus : AnalyticOnNhd ℂ (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ)) gaussCutPlane :=
    hlocal.2.1.analyticOnNhd gaussCutPlane_isOpen
  have hmid : (1 / 2 : ℂ) ∈ gaussCutPlane := by
    norm_num [gaussCutPlane]
  have hwr := (hlocal.2.2.1 (1 / 2 : ℂ) hmid).2.2
  have hδ0 : (c : ℂ) - (a : ℂ) - (b : ℂ) ≠ 0 := by
    intro hz
    apply hδ 0
    have hz' : ((c - a - b : ℝ) : ℂ) = 0 := by grind
    exact_mod_cast hz'
  have hmid0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmid1 : 1 - (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hpow0 : (1 / 2 : ℂ) ^ (-(c : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hmid0)
  have hpow1 : (1 - (1 / 2 : ℂ)) ^
      ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hmid1)
  have hWmid :
      gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ) (1 / 2 : ℂ) *
          deriv (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (1 / 2 : ℂ) -
        deriv (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ)) (1 / 2 : ℂ) *
          gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ) (1 / 2 : ℂ) ≠ 0 := by
    grind
  have hEq : ∀ z ∈ gaussCutPlane,
      hermitianQuadraticTensor (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ))
        (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (A : ℂ) (B : ℂ) (B : ℂ) (D : ℂ) z =
      hermitianQuadraticTensor (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ))
        (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (α₁ : ℂ) 0 0 (δ₁ : ℂ) z := by
    intro z hz
    have hminus := hminusConn z hz
    have hplus := hplusConn z hz
    have hminus' : gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z =
        (u : ℂ) * gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ) z +
          (v : ℂ) * gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ) z := by
      grind
    have hplus' : gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z =
        (w : ℂ) * gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ) z +
          (x : ℂ) * gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ) z := by
      grind
    have hOrig := hrep z hz
    rw [hβ] at hOrig
    have hOrigTensor : (T z : ℂ) = hermitianQuadraticTensor
        (gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ))
        (gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (α : ℂ) 0 0 (δ : ℂ) z := by
      simpa [hermitianQuadraticTensor, star_mul, mul_comm, mul_left_comm, mul_assoc] using hOrig
    have hz' := one_sub_gaussCutPlane_subset_gaussCutPlane hz
    have hRef := hrep₁ (1 - z) hz'
    rw [hβ₁] at hRef
    have hRefTensor : (T z : ℂ) = hermitianQuadraticTensor
        (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ))
        (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (α₁ : ℂ) 0 0 (δ₁ : ℂ) z := by
      calc
        (T z : ℂ) = (T (1 - (1 - z)) : ℂ) := by congr 1; ring_nf
        _ = (T₁ (1 - z) : ℂ) := rfl
        _ = hermitianQuadraticTensor
            (gaussFMinus H (a : ℂ) (b : ℂ) (c₁ : ℂ))
            (gaussFPlus H (a : ℂ) (b : ℂ) (c₁ : ℂ))
            (α₁ : ℂ) 0 0 (δ₁ : ℂ) (1 - z) := by
          simpa [hermitianQuadraticTensor, star_mul, mul_comm, mul_left_comm, mul_assoc] using hRef
        _ = hermitianQuadraticTensor
            (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ))
            (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ))
            (α₁ : ℂ) 0 0 (δ₁ : ℂ) z := by
          have hc₁cast : (c₁ : ℂ) = 1 + (a : ℂ) + (b : ℂ) - (c : ℂ) := by
            dsimp [c₁]
            push_cast
            ring
          have hfm : gaussFMinus H (a : ℂ) (b : ℂ) (c₁ : ℂ) (1 - z) =
              gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ) z := by
            rw [hc₁cast]
            rfl
          have hfp : gaussFPlus H (a : ℂ) (b : ℂ) (c₁ : ℂ) (1 - z) =
              gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ) z := by
            rw [hc₁cast]
            exact gaussFPlus_reflection_eq_gaussGPlus
          simp [hermitianQuadraticTensor, hfm, hfp]
    have hchange : hermitianQuadraticTensor
        (gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ))
        (gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (α : ℂ) 0 0 (δ : ℂ) z =
      hermitianQuadraticTensor (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ))
        (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ)) (A : ℂ) (B : ℂ) (B : ℂ) (D : ℂ) z := by
      simp only [hermitianQuadraticTensor]
      rw [hminus', hplus']
      simp [A, B, D, star_add, star_mul, mul_add, add_mul]
      ring_nf
    grind
  have hcoeff := hermitianTensor_coefficients_eq_of_eqOn gaussCutPlane_isOpen hGminus hGplus hmid A B B D α₁ 0 0 δ₁ hWmid hEq
  have hBcomplex  := hcoeff.2.1
  have hB  := Complex.ofReal_injective hBcomplex
  have hGammaDelta : Real.Gamma (c - a - b) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro n hn
    apply hδ (-(n : ℤ))
    push_cast at hn ⊢
    linarith
  have hGammaNegDelta : Real.Gamma (a + b - c) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro n hn
    apply hδ n
    push_cast at hn ⊢
    linarith
  have hfactor  :=
    mul_ne_zero hGammaDelta hGammaNegDelta
  have hfactorization :
      B = Real.Gamma (c - a - b) * Real.Gamma (a + b - c) *
        (gaussK₁ a b c * α + gaussK₂ a b c * δ) := by
    dsimp [B, u, v, w, x, gaussK₁, gaussK₂]
    ring
  have hconstraint : gaussK₁ a b c * α + gaussK₂ a b c * δ = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hfactor
    rw [← hfactorization, hB]
  refine ⟨α, δ, ?_, hconstraint⟩
  intro z hz
  have hOrig := hrep z hz
  apply Complex.ofReal_injective
  calc
    (T z : ℂ) = gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z *
        star ((α : ℂ) * gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z) +
      gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z *
        star ((δ : ℂ) * gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z) := by
      simpa [hβ] using hOrig
    _ = (α : ℂ) * (gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z *
          star (gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z)) +
        (δ : ℂ) * (gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z *
          star (gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z)) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = (α : ℂ) * Complex.normSq (gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z) +
        (δ : ℂ) * Complex.normSq (gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z) := by
      rw [complex_mul_star_eq_normSq, complex_mul_star_eq_normSq]
    _ = (α : ℂ) * (‖gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) z‖ ^ 2 : ℝ) +
        (δ : ℂ) * (‖gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) z‖ ^ 2 : ℝ) := by
      simp only [Complex.normSq_eq_norm_sq]
    _ = ((α * ‖gaussFMinus H a b c z‖ ^ 2 +
        δ * ‖gaussFPlus H a b c z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring

end DOZZ.Proofs
