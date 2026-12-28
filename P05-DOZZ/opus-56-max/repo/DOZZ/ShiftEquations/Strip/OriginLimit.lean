module

public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.GMC.SharpMoments.ReverseJensen
import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.TwoSided.InverseMoments
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Correlations.Tails.WilliamsPolarMassLaw
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Brownian.Reflection.MomentAssembly
public import DOZZ.GMC.Moments.WeightedCutoffSubunit

@[expose] public noncomputable section

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The Gauss parameter `A` on the diagonal, as a function of the charge. -/
def crossA (γ ε : ℝ) (z : ℂ) : ℂ :=
  (γ / 4 : ℂ) * (2 * z + ε - Q γ - γ) - 1 / 2

/-- The Gauss parameter `C` on the diagonal. -/
def crossC (γ : ℝ) (z : ℂ) : ℂ := 1 - (γ / 2 : ℂ) * (Q γ - z)

/-- The analytic γ/2-crossing multiplier on the diagonal. -/
def crossingMultiplierDiag (γ ε : ℝ) (z : ℂ) : ℂ :=
  -(4 * Real.pi / γ ^ 2 : ℂ) * Complex.Gamma (crossA γ ε z + 1) *
    (Complex.Gamma (1 - crossA γ ε z))⁻¹ * lFun ((γ / 4 * (ε - γ / 2) : ℝ) : ℂ) *
    (lFun (crossC γ z))⁻¹ * (lFun (-(γ : ℂ) ^ 2 / 4) * lFun ((γ : ℂ) * ε / 2))⁻¹

variable {r : ℝ} {φ : ℂ → ℂ} {w : ℂ} {Ω : Type*} {μ : ℝ} [MeasurableSpace Ω] {φ₁ : ℂ → ℂ} {γ : ℝ}
  {P : Measure Ω} {φ₂ : ℂ → ℂ} {X : Ω → Distr} {φ₃ : ℂ → ℂ} {N : ℕ} {α' : ℝ} (ν₀ : ℝ) {ε : ℝ}
  {z : ℂ} (h₁ : DifferentiableAt ℂ φ₁ z) {M : Ω → Measure ℂ} {ν : ℝ} (hγ : 0 < γ) (α : Fin N → ℝ)
  (h₂ : DifferentiableAt ℂ φ₂ z) (hX : IsEquatorGFF P X) {a : ℝ} (hγ2 : γ < 2) (hμ : 0 < μ)
  (hφ : DifferentiableAt ℂ φ z) (h₃ : DifferentiableAt ℂ φ₃ z)
  (B : ℝ → Ω → BrownianPath × BrownianPath) {Z : Ω → Measure ℝ} (hν : 0 < ν) (hε₁ : γ / 2 < ε)
  (hM : IsGMCOf P X γ M) (αinf : ℝ) (hZ : IsLateralGMCOf P γ Z) (hε₂ : ε < 2 / γ)
  (hE : 0 < (1 - (γ : ℂ) * φ₂ z / 2).re)

/-- A real number strictly between two consecutive integers is not a non-positive integer. -/
theorem real_ne_neg_nat_of_frac {k : ℤ} (h1 : k < r) (h2 : r < k + 1) :
    ∀ m : ℕ, r ≠ -m := by
  intro m hm
  rw [hm] at h1 h2
  have h3 : k < -m := by exact_mod_cast h1
  have h4 : -m < k + 1 := by exact_mod_cast h2
  omega

include hγ in
/-- The Gauss parameters of the diagonal γ/2 crossing. -/
theorem gaussParameters_diag :
    gaussParameterA γ (γ / 2) a ε a = γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) ∧
      gaussParameterB γ (γ / 2) a ε a = γ / 4 * (ε - γ / 2) ∧
      gaussParameterC γ (γ / 2) a = 1 - γ / 2 * (Q γ - a) ∧
      gaussParameterA γ (γ / 2) a ε a + gaussParameterB γ (γ / 2) a ε a -
          gaussParameterC γ (γ / 2) a = γ * ε / 2 - γ ^ 2 / 4 - 1 := by
  unfold gaussParameterA gaussParameterB gaussParameterC Q
  grind

/-- The real `l`-function `l(r) = Γ(r)/Γ(1-r)`. -/
def lR (r : ℝ) : ℝ := Real.Gamma r / Real.Gamma (1 - r)

theorem lFun_ofReal_eq_lR : lFun r =  lR r  := lFun_real_argument r

theorem lFun_ofReal_re_eq_lR : (lFun r).re = lR r := by
  show (lFun r).re = Real.Gamma r / Real.Gamma _
  rw [lFun_real_argument, Complex.ofReal_re]

/-- `l` is nonzero on `(0, 1)`. -/
theorem lR_ne_zero_of_mem_unit (h0 : 0 < r) (h1 : r < 1) : lR r ≠ 0 :=
  div_ne_zero (by positivity) (by positivity)

/-- `l` is nonzero on `(-1, 0)`. -/
theorem lR_ne_zero_of_mem_neg (h0 : -1 < r) (h1 : r < 0) : lR r ≠ 0 := by
  refine div_ne_zero (Real.Gamma_ne_zero (real_ne_neg_nat_of_frac (k := -1) ?_ ?_))
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  · grind
  grind

/-- `l(y) l(1-y) = 1` on `(-1, 0)`. -/
theorem lR_mul_lR_one_sub {y : ℝ} (h0 : -1 < y) (h1 : y < 0) : lR y * lR (1 - y) = 1 := by
  have hy1 : ∀ m : ℕ, y ≠ _ := real_ne_neg_nat_of_frac (k := -1) (by grind)
    (by grind)
  have hy2 : Real.Gamma (1 - y) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have := Real.Gamma_ne_zero hy1
  unfold lR
  grind

/-- The pure algebra of the multiplier identity, over opaque values. -/
theorem multiplier_algebra {π x GA1 G1A lA lB lC ly l1y lm le : ℝ} (hμ : μ ≠ 0) (hly : ly * l1y = 1) (hlA : x * lA = 4 / γ ^ 2 * (GA1 / G1A)) :
    μ⁻¹ * x * (-μ * π * (lA * lB) / (lC * ly * lm * le * l1y)) =
      -(4 * π / γ ^ 2) * GA1 * G1A⁻¹ * lB * lC⁻¹ * (lm * le)⁻¹ := by
  grind

include hγ hε₁ hε₂

/-- The bounds on the diagonal parameters. -/
theorem cross_bounds :
    (-1 < γ * ε / 2 - γ ^ 2 / 4 - 1 ∧ γ * ε / 2 - γ ^ 2 / 4 - 1 < 0) ∧
      (0 < γ * ε / 2 ∧ γ * ε / 2 < 1) ∧ (-1 < - γ ^ 2  / 4 ∧ - γ ^ 2  / 4 < 0) ∧
       0 < γ / 4 * (ε - γ / 2) ∧ γ / 4 * (ε - γ / 2) < 1  := by
  have h1  := mul_lt_mul_of_pos_left hε₁ hγ
  have h2 : γ * ε / 2 < 1 := by
    have := mul_lt_mul_of_pos_left hε₂ hγ
    grind
  have h3 : 0 < γ ^ 2 := by positivity
  grind

include hμ

/-- **The unit crossing multiplier on the crossing region, in closed form.** -/
theorem gammaHalfUnitCrossingMultiplier_diag_real (hx : 0 < (2 * a + ε - γ / 2 - 2 * Q γ) / γ) :
    gammaHalfUnitCrossingMultiplier γ μ a ε a =
      -(4 * Real.pi / γ ^ 2) * Real.Gamma (γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) + 1) *
        (Real.Gamma (1 - γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ)))⁻¹ *
        lR (γ / 4 * (ε - γ / 2)) * (lR (1 - γ / 2 * (Q γ - a)))⁻¹ *
        (lR (- γ ^ 2  / 4) * lR (γ * ε / 2))⁻¹ := by
  obtain ⟨hA, hB, hC, hy⟩ := gaussParameters_diag   hγ
  obtain ⟨hyb, -, -, -⟩ := cross_bounds hγ hε₁ hε₂
  unfold gammaHalfUnitCrossingMultiplier gammaHalfCrossingMultiplier
  rw [show (a + a + ε + γ / 2 - 2 * Q γ) / γ =
      (2 * a + ε - γ / 2 - 2 * Q γ) / γ + 1 by grind, show (a + a + ε - γ / 2 - 2 * Q γ) / γ = (2 * a + ε - γ / 2 - 2 * Q γ) / γ by ring_nf, show Real.Gamma _ /
      Real.Gamma _ = (2 * a + ε - γ / 2 - 2 * Q γ) / γ by
      simp [Real.Gamma_add_one hx.ne', mul_div_assoc, div_self (Real.Gamma_pos_of_pos hx).ne'], hy, hA, hB, hC, show 2 + γ ^ 2 / 4 - γ * ε / 2 = 1 - (γ * ε / 2 - γ ^ 2 / 4 - 1) by ring]
  simp only [lFun_ofReal_re_eq_lR]
  exact multiplier_algebra hμ.ne' (lR_mul_lR_one_sub hyb.1 hyb.2) (by
      unfold lR
      rw [Real.Gamma_add_one (by positivity)]
      field_simp)

omit hγ hε₁ hε₂ hμ

/-- The real closed form of the analytic multiplier at a real charge. -/
def crossingMultiplierReal (γ ε a : ℝ) : ℝ :=
  -(4 * Real.pi / γ ^ 2) * Real.Gamma (γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) + 1) *
    (Real.Gamma (1 - γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ)))⁻¹ *
    lR (γ / 4 * (ε - γ / 2)) * (lR (1 - γ / 2 * (Q γ - a)))⁻¹ *
    (lR (-(γ ^ 2) / 4) * lR (γ * ε / 2))⁻¹

include hγ in
/-- **The analytic multiplier at a real charge is the real closed form.** -/
theorem crossingMultiplierDiag_ofReal :
    crossingMultiplierDiag γ ε a =  crossingMultiplierReal γ ε a  := by
  unfold crossingMultiplierDiag crossingMultiplierReal crossC
  rw [show ∀ (ε a : ℝ), crossA γ ε (a : ℂ) = ((γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) by
      intro ε a
      unfold crossA
      have hγ0  := Complex.ofReal_ne_zero.mpr hγ.ne'
      rw [Q]
      push_cast
      grind, show (1 : ℂ) -  γ / 2  * (Q γ - a) =
      (1 - γ / 2 * (Q γ - a) : ℝ) by simp,
    show  -γ ^ 2 / 4  = ((- γ ^ 2  / 4 : ℝ) : ℂ) by simp,
    show  (γ : ℂ) * ε / 2  = ((γ * ε / 2 : ℝ) : ℂ) by simp,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR,
    show (γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) + 1 =
      ((γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) + 1 : ℝ) : ℂ) by simp,
    show (1 : ℂ) - ((γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) =
      ((1 - γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) by simp,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  simp

/-- The strip `γ/2 < Re z < Q` of the reflection charges. -/
def reflectionStrip (γ : ℝ) : Set ℂ := {z | γ / 2 < z.re ∧ z.re < Q γ}

theorem isOpen_reflectionStrip : IsOpen (reflectionStrip γ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- A complex number of positive real part is not a non-positive integer. -/
theorem ne_neg_nat_of_re_pos (h : 0 < w.re) : ∀ m : ℕ, w ≠ -m := by
  grind [Complex.neg_re, Complex.natCast_re]

theorem crossA_add_one_re :
    (crossA γ ε z + 1).re = γ / 4 * (2 * z.re + ε - Q γ - γ) + 1 / 2 := by
  unfold crossA
  simp
  ring

theorem one_sub_crossC_re : (1 - crossC γ z).re = γ / 2 * (Q γ - z.re) := by
  unfold crossC
  simp

/-- `l(w)⁻¹ = Γ(1-w) Γ(w)⁻¹`. -/
theorem lFun_inv : (lFun w)⁻¹ = Complex.Gamma (1 - w) * (Complex.Gamma w)⁻¹ := by
  unfold lFun
  field_simp

/-- The zero-mode exponent `(∑αₖ + αinf - 2Q)/γ` with a charge at infinity. -/
def infSExp {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (αinf : ℝ) : ℝ :=
  ((∑ k, α k) + αinf - 2 * Q γ) / γ

/-- The charge at infinity contributes the extra factor `|x|_+^{γ αinf}`. -/
theorem coulombWeight_inf_eq (z : Fin N → ℂ) (x : ℂ) :
    coulombWeight γ α z αinf x =
      coulombWeight γ α z 0 x * ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf) := by
  unfold coulombWeight
  simp

/-- A power of the background weight through the affine map picks up the defect. -/
theorem rpow_normPlus_affine (a b y : ℂ) {e : ℝ} :
    ENNReal.rpow (ENNReal.ofReal (normPlus (a * y + b))) e =
      ENNReal.ofReal (Real.exp (e * (affineDefect a b y + Real.log ‖a‖ / 2))) *
        ENNReal.rpow (ENNReal.ofReal (normPlus y)) e := by
  have hy := normPlus_pos y
  have hψ := normPlus_pos (a * y + b)
  simp
  rw [show normPlus _ =
      Real.exp (affineDefect .. + Real.log ‖a‖ / 2) * normPlus y by
      rw [show affineDefect .. + Real.log _ / 2 =
          Real.log _ by
          rw [Real.log_div hψ.ne' hy.ne']
          unfold affineDefect
          ring, Real.exp_log (by positivity)]
      field_simp, ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm e]

include hγ hX hγ2 hM in
/-- **Coulomb moments with a charge at infinity under affine maps**:
`E[I_{ψz}^{-s}] = |a|^{γ (∑αₖ - αinf) s/2} E[I_z^{-s}]`, `s = (∑αₖ + αinf - 2Q)/γ`. -/
theorem coulombMass_affine_moment_inf (z : Fin N → ℂ) (a b : ℂ) (ha : a ≠ 0) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf)
        (-infSExp γ α αinf) ∂P =
      ENNReal.ofReal (‖a‖ ^ (γ * ( ∑ k, α k  - αinf) * infSExp γ α αinf / 2)) *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-infSExp γ α αinf) ∂P := by
  obtain ⟨hMfin, Xc, hXc, hconv⟩ := id hM
  set s := infSExp γ α αinf with hs
  set S := ∑ k, α k with hS
  set L : Ω → ℝ := fun ω => Xc ω b (-Real.log ‖a‖) with hLdef
  set VL : ℝ := ∫ ω, L ω ^ 2 ∂P with hVLdef
  set κ := repinKappa a b with hκ
  have hapos  := norm_pos_iff.mpr ha
  have hVL : VL = 2 * κ := by
    have h := isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX b hXc (-Real.log ‖a‖) b (-Real.log ‖a‖)
    rw [repin_selfEnergy (a := a) b ha] at h
    simp_all [gaussianCovariance, pow_two]
  set J : Measure ℂ → ℝ≥0∞ := fun μ => ∫⁻ x, coulombWeight γ α z αinf (affineInv a b x) *
    ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) ∂μ with hJ
  have hcw : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) :=
    (measurable_coulombWeight α γ z αinf).comp (continuous_affineInv (a := a) b).measurable
  have hc := continuous_repinPotential (a := a) b ha
  have hw := continuous_repinWeight (a := a) b ha
  have hlaw := equatorGFF_GMC_law_transport (P := P) (X := X) (P' := P) (X' := repinField X L a b) (γ := γ) (M := M) (M' := repinChaos M L a b γ VL) hX (isEquatorGFF_repinField P X Xc a b hX hXc ha) hM (isGMCOf_repinChaos (P := P) (X := X) (M := M) (Xc := Xc) (a := a) hX γ hXc b ha hMfin hconv) hγ hγ2 (fun _ μ => ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂μ) (-s)) (by
      simp only [ENNReal.rpow_eq_pow]
      exact ((Measure.measurable_lintegral (measurable_coulombWeight α γ z αinf)).comp
        measurable_snd).pow_const _)
  -- Step 2: the repinned mass is a random multiple of `J M`
  have h2 : ∀ ω, ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ VL ω) (-s) =
      ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp (γ * s * L ω)) * ENNReal.rpow (J (M ω)) (-s)) := by
    intro ω
    rw [show ∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ VL ω = ENNReal.ofReal (Real.exp (-γ * L ω - γ ^ 2 / 2 * VL)) * ∫⁻ x, coulombWeight γ α z αinf (affineInv a b x) * ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) ∂M ω by
        have hc := continuous_repinPotential (a := a) b ha
        have hw := continuous_repinWeight (a := a) b ha
        unfold repinChaos
        have hcw : Measurable fun x => coulombWeight γ α z αinf _ :=
          (measurable_coulombWeight α γ z αinf).comp (continuous_affineInv (a := a) b).measurable
        rw [lintegral_map (measurable_coulombWeight α γ z αinf) (continuous_affineInv (a := a) b).measurable,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hcw,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext x
        simp only [Pi.mul_apply]
        rw [Real.exp_add, mul_assoc, ENNReal.ofReal_mul (by positivity)]
        ring, ENNReal.rpow_eq_pow, inversionMoment_mul_rpow
      (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ENNReal.rpow_eq_pow]
    grind
  -- Step 3: the Cameron–Martin tilt by `γ s L`
  set L2 : Ω → ℝ := fun ω => γ * s * L ω with hL2def
  have hL2 : IsGaussianL2Limit P X L2 :=
    IsGaussianL2Limit.const_mul (γ * s) (isCircleAverage_isGaussianL2Limit (P := P) (X := X) (Xc := Xc) hX hXc b (-Real.log ‖a‖))
  have hVar2 : gaussianVariance P L2 = (γ * s) ^ 2 * VL := by
    simp only [gaussianVariance, gaussianCovariance, hL2def, hVLdef]
    rw [← integral_const_mul]
    ring_nf
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le (a := a) b ha
  set c2 : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => γ * s * repinPotential a b x) (continuous_const.mul hc) (|γ * s| * B)
    (fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      bound) with hc2def
  have hc2x : ∀ x, c2 x = γ * s * repinPotential a b x := fun x => rfl
  have hK : ∀ r x, gaussianCovariance P (fun ω => Xc ω x r) L2 =
      γ * s * repinPotentialAvg a b r x := by
    intro r x
    have h := isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX x hXc r b (-Real.log ‖a‖)
    simp only [gaussianCovariance] at h ⊢
    rw [show repinPotentialAvg a b r x =
        ∫ u, ∫ v, gffKernel u v ∂circleMeasure b (-Real.log ‖a‖) ∂circleMeasure x r from rfl,
      ← h, ← integral_const_mul]
    grind
  have hc2 : TendstoUniformly (fun (r : ℝ) (x : ℂ) =>
      gaussianCovariance P (fun ω => Xc ω x r) L2) c2 atTop := by
    simp_rw [hK]
    have hu := tendstoUniformly_repinPotential (a := a) b ha
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    intro ε hε
    have hpos : 0 < |γ * s| + 1 := by positivity
    filter_upwards [hu (ε / (|γ * s| + 1)) (by positivity)] with r hr x
    have h1 := hr x
    rw [Real.dist_eq] at h1 ⊢
    rw [hc2x, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)).trans_lt (by
            rw [mul_div_assoc', div_lt_iff₀ hpos]
            linarith)
  have hH : Measurable fun q : (TestFn → ℝ) × Measure ℂ => ENNReal.rpow (J q.2) (-s) := by
    measurability
  have htilt := equatorGFF_GMC_tilt (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (L := L2) (c := c2) (H := fun _ μ => ENNReal.rpow (J μ) (-s)) hX hXc hM hL2 hγ hγ2 hc2 hH
  -- Step 4: the tilted reweighted mass is a constant multiple of the Coulomb mass at `ψ z`
  set K : ℝ := ‖a‖ ^ (γ * (S - αinf) / 2) * Real.exp (γ ^ 2 * (1 + s) * κ) with hKdef
  have hKpos : 0 < K := by positivity
  have h4 : ∀ᵐ ω ∂P, J ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * c2 x))) =
      ENNReal.ofReal K * coulombMass γ (M ω) α (fun k => a * z k + b) αinf := by
    have hatoms : ∀ᵐ ω ∂P, ∀ k, M ω {a * z k + b} = 0 :=
      ae_all_iff.2 fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM _
    filter_upwards [hatoms] with ω hω
    have hD : Measurable fun x => ENNReal.ofReal (Real.exp (γ * c2 x)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hI : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) *
        ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) :=
      hcw.mul (by fun_prop)
    simp only [hJ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hI,
      coulombMass_eq_lintegral_coulombWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hnull  := measure_iUnion_null hω
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    have hxk : ∀ k, x ≠ a * z k + b := fun k h => hx (Set.mem_iUnion.2 ⟨k, h⟩)
    rw [hKdef, ← show coulombWeight γ α z αinf (affineInv a b x) * ENNReal.ofReal (Real.exp (γ ^ 2 * (1 + infSExp γ α αinf) * repinPotential a b x) * repinWeight a b x) = ENNReal.ofReal (‖a‖ ^ (γ * ((∑ k, α k) - αinf) / 2) * Real.exp (γ ^ 2 * (1 + infSExp γ α αinf) * repinKappa a b)) * coulombWeight γ α (fun k => a * z k + b) αinf x by
        set y := affineInv a b x with hydef
        have hxy  := (affine_affineInv (a := a) b ha x).symm
        have hγne  := hγ.ne'
        have hexp : γ ^ 2 * (1 + infSExp γ α αinf) + 4 = γ * ( ∑ k, α k  + αinf) := by
          unfold infSExp Q
          grind
        rw [hxy, show coulombWeight γ α (fun k => a * z k + b) αinf (a * y + b) = ENNReal.ofReal (Real.exp (γ * ((∑ k, α k) + αinf) * affineDefect a b y - γ * ((∑ k, α k) - αinf) * (Real.log ‖a‖ / 2))) * coulombWeight γ α z αinf y by
            rw [coulombWeight_inf_eq (γ := γ) α αinf _ _, coulombWeight_inf_eq (γ := γ) α αinf z y,
              coulombWeight_affine (γ := γ) (z := z) (a := a) b ha α (by grind), rpow_normPlus_affine a b y, show ENNReal.ofReal (Real.exp (γ * ( ∑ k, α k  + αinf) * affineDefect a b y -
                  γ * ( ∑ k, α k  - αinf) * (Real.log ‖a‖ / 2))) =
                ENNReal.ofReal (Real.exp (γ * (∑ k, α k) * (affineDefect a b y - Real.log ‖a‖ / 2))) *
                  ENNReal.ofReal (Real.exp (γ * αinf * (affineDefect a b y + Real.log ‖a‖ / 2))) by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
                ring_nf]
            ring, repinPotential_affine (a := a) b ha y,
          repinWeight_affine (a := a) (y := y) b ha, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_comm _ (coulombWeight _ _ _ _ _)]
        congr 2
        rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ha), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        grind]
    simp only [Pi.mul_apply, hc2x]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.exp_add]
    grind
  -- Step 5: collect the constants
  have hfac : ∀ ω, ENNReal.ofReal (Real.exp (γ * s * L ω)) =
      ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
        ENNReal.ofReal (Real.exp (L2 ω - gaussianVariance P L2 / 2)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, hVar2]
    grind
  have hmain : ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P =
      ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
          (ENNReal.rpow (ENNReal.ofReal K) (-s) *
            ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-s) ∂P)) := by
    calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp (γ * s * L ω)) * ENNReal.rpow (J (M ω)) (-s)) ∂P := hlaw.trans (by grind)
      _ = ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
              ∫⁻ ω, ENNReal.ofReal (Real.exp (L2 ω - gaussianVariance P L2 / 2)) *
                ENNReal.rpow (J (M ω)) (-s) ∂P) := by
          simp_all [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
      _ = _ := by
          rw [htilt]
          congr 2
          have hne : (ENNReal.ofReal K).rpow (-s) ≠ ⊤ := by
            rw [ENNReal.rpow_eq_pow]
            exact ENNReal.rpow_ne_top_of_ne_zero (by positivity)
              ENNReal.ofReal_ne_top
          rw [← lintegral_const_mul' _ _ hne]
          apply lintegral_congr_ae
          filter_upwards [h4] with ω hω
          rw [hω, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
            inversionMoment_mul_rpow (by positivity) ENNReal.ofReal_ne_top]
  have hconst : ENNReal.ofReal (‖a‖ ^ (γ * (S - αinf) * s / 2)) *
      (ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
          ENNReal.rpow (ENNReal.ofReal K) (-s))) = 1 := by
    have hlogK : Real.log K = γ * (S - αinf) / 2 * Real.log ‖a‖ + γ ^ 2 * (1 + s) * κ := by
      rw [hKdef, Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hapos, Real.log_exp]
    rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hKpos,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    rw [Real.rpow_def_of_pos hapos, Real.rpow_def_of_pos hKpos, hlogK, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff, hVL]
    ring
  calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-s) ∂P
      = (ENNReal.ofReal (‖a‖ ^ (γ * (S - αinf) * s / 2)) *
          (ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
              ENNReal.rpow (ENNReal.ofReal K) (-s)))) *
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-s) ∂P := by
        rw [hconst, one_mul]
    _ = ENNReal.ofReal (‖a‖ ^ (γ * (S - αinf) * s / 2)) *
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P := by
        rw [hmain]
        ring

/-- The Gauss parameter `A` of the γ/2 crossing at charges `(a', e, a)`. -/
def crossA3 (γ : ℝ) (a' e a : ℂ) : ℂ :=
  (γ / 4 : ℂ) * (a' + e + a - Q γ - γ) - 1 / 2

/-- The Gauss parameter `B` of the γ/2 crossing. -/
def crossB3 (γ : ℝ) (a' e a : ℂ) : ℂ :=
  (γ / 4 : ℂ) * (a' + e - a - Q γ) + 1 / 2

/-- The Gauss parameter `C` of the γ/2 crossing. -/
def crossC3 (γ : ℝ) (a' : ℂ) : ℂ := 1 - (γ / 2 : ℂ) * (Q γ - a')

/-- The analytic γ/2-crossing multiplier. -/
def crossingMultiplier3 (γ : ℝ) (a' e a : ℂ) : ℂ :=
  -(4 * Real.pi / γ ^ 2 : ℂ) * Complex.Gamma (crossA3 γ a' e a + 1) *
    (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ * lFun (crossB3 γ a' e a) *
    (lFun (crossC3 γ a'))⁻¹ * (lFun (-(γ : ℂ) ^ 2 / 4) * lFun ((γ : ℂ) * e / 2))⁻¹

/-- The regularized multiplier `(4/γ) B T`, holomorphic across `B = 0`. -/
def crossingMultiplier3Reg (γ : ℝ) (a' e a : ℂ) : ℂ :=
  -(4 * Real.pi / γ ^ 2 : ℂ) * Complex.Gamma (crossA3 γ a' e a + 1) *
    (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ *
    (4 / γ * (Complex.Gamma (crossB3 γ a' e a + 1) *
      (Complex.Gamma (1 - crossB3 γ a' e a))⁻¹)) *
    (lFun (crossC3 γ a'))⁻¹ * (lFun (-(γ : ℂ) ^ 2 / 4) * lFun ((γ : ℂ) * e / 2))⁻¹

/-- The real closed form of the analytic multiplier. -/
def crossingMultiplier3Real (γ α' ε α : ℝ) : ℝ :=
  -(4 * Real.pi / γ ^ 2) *
    Real.Gamma (γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) + 1) *
    (Real.Gamma (1 - γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ)))⁻¹ *
    lR (γ / 4 * (α' + ε - α - Q γ) + 1 / 2) * (lR (1 - γ / 2 * (Q γ - α')))⁻¹ *
    (lR (-(γ ^ 2) / 4) * lR (γ * ε / 2))⁻¹

include hγ in
/-- The Gauss parameters of the γ/2 crossing. -/
theorem gaussParameters_three {α : ℝ} :
    gaussParameterA γ (γ / 2) α' ε α = γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) ∧
      gaussParameterB γ (γ / 2) α' ε α = γ / 4 * (α' + ε - α - Q γ) + 1 / 2 ∧
      gaussParameterC γ (γ / 2) α' = 1 - γ / 2 * (Q γ - α') ∧
      gaussParameterA γ (γ / 2) α' ε α + gaussParameterB γ (γ / 2) α' ε α -
          gaussParameterC γ (γ / 2) α' = γ * ε / 2 - γ ^ 2 / 4 - 1 := by
  unfold gaussParameterA gaussParameterB gaussParameterC Q
  grind

theorem crossB3_ofReal (α : ℝ) :
    crossB3 γ α' ε α = (γ / 4 * (α' + ε - α - Q γ) + 1 / 2 : ℝ) := by
  unfold crossB3
  simp

theorem crossC3_ofReal : crossC3 γ α' = (1 - γ / 2 * (Q γ - α') : ℝ) := by
  unfold crossC3
  simp

include hγ

/-- **The analytic multiplier at real charges is the real closed form.** -/
theorem crossingMultiplier3_ofReal (α : ℝ) :
    crossingMultiplier3 γ α' ε α =  crossingMultiplier3Real γ α' ε α  := by
  unfold crossingMultiplier3 crossingMultiplier3Real
  rw [show ∀ (α' ε α : ℝ), crossA3 γ α' ε α = ((γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) by
      intro α' ε α
      unfold crossA3
      have hγ0  := Complex.ofReal_ne_zero.mpr hγ.ne'
      rw [Q]
      push_cast
      grind, crossB3_ofReal, crossC3_ofReal,
    show  -γ ^ 2 / 4  = ((- γ ^ 2  / 4 : ℝ) : ℂ) by simp,
    show  (γ : ℂ) * ε / 2  = ((γ * ε / 2 : ℝ) : ℂ) by simp,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR,
    show (γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) + 1 =
      ((γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) + 1 : ℝ) : ℂ) by simp,
    show (1 : ℂ) - ((γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) =
      ((1 - γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) by simp,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  simp

include hε₁ hε₂ hμ in
/-- **On the crossing region the unit multiplier is the analytic one.** -/
theorem gammaHalfUnitCrossingMultiplier_eq_three {α : ℝ} (hx : 0 < (α + α' + ε - γ / 2 - 2 * Q γ) / γ) :
     gammaHalfUnitCrossingMultiplier γ μ α' ε α  = crossingMultiplier3 γ α' ε α := by
  rw [crossingMultiplier3_ofReal hγ, show gammaHalfUnitCrossingMultiplier γ μ α' ε α = crossingMultiplier3Real γ α' ε α by
      obtain ⟨hA, hB, hC, hy⟩ := gaussParameters_three    hγ
      obtain ⟨hyb, -, -, -⟩ := cross_bounds hγ hε₁ hε₂
      set x := (α + α' + ε - γ / 2 - 2 * Q γ) / γ with hxdef
      unfold gammaHalfUnitCrossingMultiplier gammaHalfCrossingMultiplier crossingMultiplier3Real
      rw [show (α + α' + ε + γ / 2 - 2 * Q γ) / γ = x + 1 by grind, ← hxdef, show Real.Gamma _ / Real.Gamma x = x by
          simp [Real.Gamma_add_one hx.ne', mul_div_assoc, div_self (Real.Gamma_pos_of_pos hx).ne'], hy, hA, hB, hC, show 2 + γ ^ 2 / 4 - γ * ε / 2 = 1 - (γ * ε / 2 - γ ^ 2 / 4 - 1) by ring]
      simp only [lFun_ofReal_re_eq_lR]
      exact multiplier_algebra hμ.ne' (lR_mul_lR_one_sub hyb.1 hyb.2) (by
          unfold lR
          rw [Real.Gamma_add_one (by positivity)]
          field_simp)]

omit hγ

/-- The analytic multiplier as a product of Gamma factors. -/
theorem crossingMultiplier3_eq (a' e a : ℂ) :
    crossingMultiplier3 γ a' e a =
      -(4 * Real.pi / γ ^ 2) * Complex.Gamma (crossA3 γ a' e a + 1) *
        (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ *
        (Complex.Gamma (crossB3 γ a' e a) * (Complex.Gamma (1 - crossB3 γ a' e a))⁻¹) *
        (Complex.Gamma (1 - crossC3 γ a') * (Complex.Gamma (crossC3 γ a'))⁻¹) *
        ((lFun (-γ ^ 2 / 4))⁻¹ *
          (Complex.Gamma (1 - γ * e / 2) * (Complex.Gamma (γ * e / 2))⁻¹)) := by
  unfold crossingMultiplier3
  grind [lFun_inv, mul_inv]

/-- The regularized multiplier as a product of Gamma factors. -/
theorem crossingMultiplier3Reg_eq (a' e a : ℂ) :
    crossingMultiplier3Reg γ a' e a =
      -(4 * Real.pi / γ ^ 2) * Complex.Gamma (crossA3 γ a' e a + 1) *
        (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ *
        (4 / γ * (Complex.Gamma (crossB3 γ a' e a + 1) *
          (Complex.Gamma (1 - crossB3 γ a' e a))⁻¹)) *
        (Complex.Gamma (1 - crossC3 γ a') * (Complex.Gamma (crossC3 γ a'))⁻¹) *
        ((lFun (-γ ^ 2 / 4))⁻¹ *
          (Complex.Gamma (1 - γ * e / 2) * (Complex.Gamma (γ * e / 2))⁻¹)) := by
  unfold crossingMultiplier3Reg
  grind [lFun_inv, mul_inv]

/-- Off `B = 0` the regularized multiplier is `(4/γ) B T`. -/
theorem crossingMultiplier3Reg_eq_mul {a' e a : ℂ} (hB : crossB3 γ a' e a ≠ 0) :
    crossingMultiplier3Reg γ a' e a = 4 / γ * crossB3 γ a' e a * crossingMultiplier3 γ a' e a := by
  grind [crossingMultiplier3Reg_eq, crossingMultiplier3_eq]

include hφ

/-- Holomorphy of `Γ ∘ φ` at a point where `Re φ > 0`. -/
theorem differentiableAt_Gamma_comp (hre : 0 < (φ z).re) : DifferentiableAt ℂ (fun w => Complex.Gamma (φ w)) z :=
  (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hre)).comp z hφ

/-- Holomorphy of `1/Γ ∘ φ`. -/
theorem differentiableAt_inv_Gamma_comp :
    DifferentiableAt ℂ (fun w => (Complex.Gamma (φ w))⁻¹) z :=
  (Complex.differentiable_one_div_Gamma _).comp z hφ

variable (hA : 0 < (crossA3 γ (φ₁ z) (φ₂ z) (φ₃ z) + 1).re) (hC : 0 < (1 - crossC3 γ (φ₁ z)).re)

omit hφ

include h₁ h₂ h₃ hE hA hC

/-- **The analytic multiplier is holomorphic along holomorphic charge curves** where
`Re(A+1)`, `Re B`, `Re(1-C)` and `Re(1-γε/2)` are positive. -/
theorem differentiableAt_crossingMultiplier3 (hB : 0 < (crossB3 γ (φ₁ z) (φ₂ z) (φ₃ z)).re) :
    DifferentiableAt ℂ (fun w => crossingMultiplier3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
  simp_rw [crossingMultiplier3_eq]
  have hAd : DifferentiableAt ℂ (fun w => crossA3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossA3
    fun_prop
  have hBd : DifferentiableAt ℂ (fun w => crossB3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossB3
    fun_prop
  have hCd : DifferentiableAt ℂ (fun w => crossC3 γ (φ₁ w)) z := by
    unfold crossC3
    fun_prop
  have hEd : DifferentiableAt ℂ (fun w => γ * φ₂ w / 2) z := by fun_prop
  exact ((((((differentiableAt_const _).mul
    (differentiableAt_Gamma_comp (hAd.add_const 1) hA)).mul
    (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hAd))).mul
    ((differentiableAt_Gamma_comp hBd hB).mul
      (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hBd)))).mul
    ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hCd) hC).mul
      (differentiableAt_inv_Gamma_comp hCd))).mul
    ((differentiableAt_const _).mul
      ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hEd) hE).mul
        (differentiableAt_inv_Gamma_comp hEd))))

/-- **The regularized multiplier is holomorphic along holomorphic charge curves** where
`Re(A+1)`, `Re(B+1)`, `Re(1-C)` and `Re(1-γε/2)` are positive. -/
theorem differentiableAt_crossingMultiplier3Reg (hB : 0 < (crossB3 γ (φ₁ z) (φ₂ z) (φ₃ z) + 1).re) :
    DifferentiableAt ℂ (fun w => crossingMultiplier3Reg γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
  simp_rw [crossingMultiplier3Reg_eq]
  have hAd : DifferentiableAt ℂ (fun w => crossA3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossA3
    fun_prop
  have hBd : DifferentiableAt ℂ (fun w => crossB3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossB3
    fun_prop
  have hCd : DifferentiableAt ℂ (fun w => crossC3 γ (φ₁ w)) z := by
    unfold crossC3
    fun_prop
  have hEd : DifferentiableAt ℂ (fun w => γ * φ₂ w / 2) z := by fun_prop
  exact ((((((differentiableAt_const _).mul
    (differentiableAt_Gamma_comp (hAd.add_const 1) hA)).mul
    (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hAd))).mul
    ((differentiableAt_const _).mul ((differentiableAt_Gamma_comp (hBd.add_const 1) hB).mul
      (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hBd))))).mul
    ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hCd) hC).mul
      (differentiableAt_inv_Gamma_comp hCd))).mul
    ((differentiableAt_const _).mul
      ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hEd) hE).mul
        (differentiableAt_inv_Gamma_comp hEd))))

omit h₁ h₂ h₃ hE hA hC

include hγ hZ

/-- The initial conditioned unit block has small-power expectation tending to one, uniformly
through the zero-drift endpoint. This is the lower bound used after Williams disintegration. -/
theorem lastone_positiveDrift_uniform_moments (hB : ∀ ν , 0 < ν → ν ≤ ν₀ → IsTwoSidedConditionedBrownianProcess P (B ν) ν) (hInd : ∀ ν , 0 < ν → ν ≤ ν₀ → IndepFun (B ν) Z P) :
    (∃ u : ℝ, 0 < u ∧ ∃ C , C < ⊤ ∧ ∀ ν , 0 < ν → ν ≤ ν₀ →
      ∫⁻ ω, twoSidedReflectionMass γ (B ν) Z ω ^ u ∂P ≤ C) ∧
    ∀ v : ℝ, 0 < v → ∃ C , C < ⊤ ∧ ∀ ν , 0 < ν → ν ≤ ν₀ →
      ∫⁻ ω, initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ (-v) ∂P ≤ C := by
  obtain ⟨C, hC, hCb⟩ := twoSidedReflectionMass_rpow_lintegral_le_zeroDrift ν₀ hγ (by norm_num) hZ.2.2.2.1 hZ.2.2.2.2.1 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (by norm_num) (lateralGMC_singleton_ae 0 hZ) (lateralGMC_Icc_unit_moment_le_intensity P γ (1 / 2) Z hZ (by norm_num) (by norm_num))
  refine ⟨⟨1 / 2, by norm_num, C, hC, fun ν hν hν₀' =>
    hCb ν hν₀' _ (hB ν hν hν₀') (hInd ν hν hν₀')⟩, ?_⟩
  intro v hv
  obtain ⟨Cv, hCv, hCvb⟩ := initialUnitBlockMass_inverse_moment_le ν₀ hγ hZ.2.2.2.1 hZ.2.2.2.2.1 hv
  refine ⟨Cv * ∫⁻ ω, Z ω _ ^ (-v) ∂P,
    ENNReal.mul_lt_top hCv (lateralGMC_unit_inverse_moment_lt_top hZ v hv), ?_⟩
  intro ν hν hν₀'
  exact hCvb ν hν₀' _ (hB ν hν hν₀').1
    ((hInd ν hν hν₀').comp measurable_fst measurable_id)

/-- The initial unit-block critical moment requires only the positive-drift family, so it
applies directly to the supplied-space source witness. -/
theorem lastone_initialUnitBlock_smallPower_limit (hν₀ : 0 < ν₀) (hB : ∀ ν , 0 < ν → ν ≤ ν₀ → IsTwoSidedConditionedBrownianProcess P (B ν) ν) (hInd : ∀ ν , 0 < ν → ν ≤ ν₀ → IndepFun (B ν) Z P) {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (hepos : ∀ ν , 0 < ν → 0 < e ν) :
    Tendsto (fun ν => (∫⁻ ω,
      initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ e ν ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  let  := hZ.2.2.1
  have hmom := lastone_positiveDrift_uniform_moments    ν₀ hγ B hZ hB hInd
  obtain ⟨u, hu, Cu, hCu, hUb⟩ := hmom.1
  obtain ⟨Cv, hCv, hVb⟩ := hmom.2 1 one_pos
  let J : ℝ → Ω → ℝ≥0∞ := fun ν ω => initialUnitBlockMass γ (B ν ω).1 (Z ω)
  have hJm ν hν hν₀' : AEMeasurable (J ν) P :=
    initialUnitBlockMass_aemeasurable (P := P) (γ := γ) (Z := Z) (hB ν hν hν₀').1.1 hZ.2.2.2.1 hZ.2.2.2.2.1
  have hJU ν hν hν₀'  := (lintegral_mono fun ω => ENNReal.rpow_le_rpow
                             (twosided_initial_block_le_mass γ Z ω) hu.le).trans (hUb ν hν hν₀')
  have hJV ν hν hν₀'  := hVb ν hν hν₀'
  have hIoo : ∀ᶠ ν in 𝓝[>] _, ν ∈ Ioo 0 ν₀ := Ioo_mem_nhdsGT hν₀
  apply lastone_smallPower_moment_tendsto_one (P := P) (f := J) (e := e) (u := u) (v := 1) (Cu := Cu) (Cv := Cv) one_pos hu hCu hCv he
  · apply hIoo.mono <;> grind
  · apply hIoo.mono <;> grind
  · filter_upwards [hIoo] with ν hν
    have hm := hJm ν hν.1 hν.2.le
    filter_upwards [ ae_lt_top'
       (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm)
       (lt_of_le_of_lt (hJU ν hν.1 hν.2.le) hCu).ne ,  ae_lt_top'
                (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm)
                (lt_of_le_of_lt (hJV ν hν.1 hν.2.le) hCv).ne ] with ω hU hV
    change _ ^ u < ⊤ at hU
    change _ ^ _ < ⊤ at hV
    constructor
    · apply pos_iff_ne_zero.mpr
      intro h0
      simp_all
    · apply lt_top_iff_ne_top.mpr
      intro ht
      simp_all
  · apply hIoo.mono <;> grind
  · apply hIoo.mono <;> grind

omit hZ

include hν

/-- On an independent maximum/mass carrier the critical small-power moment factors exactly. -/
theorem lastone_height_product_moment [SFinite P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
     ∫⁻ z ,
      (ENNReal.ofReal (Real.exp (γ * z.1)) * f z.2) ^ (ν / γ)
        ∂(brownianMaximumReferenceLaw ν).prod P  =
      2 * ∫⁻ ω, f ω ^ (ν / γ) ∂P := by
  have heq m ω :
      (ENNReal.ofReal (Real.exp (γ * m)) * f ω) ^ (ν / γ) =
      ENNReal.ofReal (Real.exp (ν * m)) * f ω ^ (ν / γ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennreal_exp_rpow]
    field_simp
  calc
    _ = ∫⁻ z ,
        ENNReal.ofReal (Real.exp (ν * z.1)) * f z.2 ^ (ν / γ)
          ∂(brownianMaximumReferenceLaw ν).prod P := lintegral_congr fun z => heq z.1 z.2
    _ = (∫⁻ m, ENNReal.ofReal (Real.exp (ν * m)) ∂brownianMaximumReferenceLaw ν) *
        ∫⁻ ω, f ω ^ (ν / γ) ∂P := lintegral_prod_mul (by fun_prop : Measurable
                     fun m  => ENNReal.ofReal (Real.exp (ν * m))).aemeasurable
          (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf)
    _ = _ := by rw [show  ∫⁻ m, ENNReal.ofReal (Real.exp (ν * m)) ∂brownianMaximumReferenceLaw ν  = 2 by
                    let d : ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal
                      (if 0 < m then 2 * ν * Real.exp (-2 * ν * m) else 0)
                    let d' : ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal
                      (if 0 < m then 2 * (ν / 2) * Real.exp (-2 * (ν / 2) * m) else 0)
                    have hprob : IsProbabilityMeasure (brownianMaximumReferenceLaw (ν / 2)) :=
                      isProbabilityMeasure_brownianMaximumReferenceLaw (by positivity)
                    rw [brownianMaximumReferenceLaw,
                      lintegral_withDensity_eq_lintegral_mul _ (by
                        apply ENNReal.measurable_ofReal.comp
                        apply Measurable.ite (by measurability)
                        · fun_prop
                        fun_prop) (by fun_prop)]
                    change  ∫⁻ m, d m * ENNReal.ofReal _ ∂volume  = _
                    simp_rw [show ∀ m : ℝ, d m * ENNReal.ofReal (Real.exp (ν * m)) = 2 * d' m by
                        intro m
                        by_cases hm : 0 < m
                        · dsimp [d, d']
                          rw [ite_eq_left hm, ite_eq_left hm, ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
                            ← ENNReal.ofReal_mul (by norm_num)]
                          congr 1
                          rw [mul_assoc, ← Real.exp_add]
                          ring_nf
                        simp [d, d', ite_eq_right hm]]
                    rw [lintegral_const_mul' _ _ (by norm_num), show  ∫⁻ m, d' m ∂volume  = 1 by
                        have h := hprob.measure_univ
                        rw [brownianMaximumReferenceLaw, withDensity_apply _ MeasurableSet.univ,
                          Measure.restrict_univ] at h
                        assumption, mul_one]]

/-- On the Williams model, the critical moment is between twice the initial-block moment
and twice the full reflection-mass moment. The cutoff may depend on the maximum. -/
theorem lastone_williamsModel_moment_bounds [IsProbabilityMeasure P] {B : Ω → BrownianPath × BrownianPath} (hBm : AEMeasurable B P) (hZm : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Icc a b) < ⊤) :
    2 *  ∫⁻ ω, initialUnitBlockMass γ (B ω).1 (Z ω) ^ (ν / γ) ∂P  ≤
       ∫⁻ z ,
        williamsMassFunctional γ
          (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)
            ^ (ν / γ) ∂(brownianMaximumReferenceLaw ν).prod P  ∧
       ∫⁻ z ,
        williamsMassFunctional γ
          (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)
            ^ (ν / γ) ∂(brownianMaximumReferenceLaw ν).prod P  ≤
        2 *  ∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ (ν / γ) ∂P  := by
  let  :=
    isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hpair := hBm.prodMk hZm
  have hIm : AEMeasurable (twoSidedReflectionMass γ B Z) P :=
    (aemeasurable_reflectionMassInput_map_of_locallyFinite γ hpair (by
      filter_upwards [hfin] with ω hω n
      bound)).comp_aemeasurable hpair
  have heq : ∀ᵐ z  ∂(brownianMaximumReferenceLaw ν).prod P,
      williamsMassFunctional γ
        (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2) =
        ENNReal.ofReal (Real.exp (γ * z.1)) * twoSidedReflectionCutMass γ z.1 B Z z.2 := by
    filter_upwards [(measurePreserving_snd  ).quasiMeasurePreserving.ae hfin] with z hz
    exact williamsMassFunctional_lastExit γ hz
  constructor
  · rw [← lastone_height_product_moment hγ hν (initialUnitBlockMass_aemeasurable  hBm.fst hZm hfin)]
    apply lintegral_mono_ae
    filter_upwards [heq] with z hz
    rw [hz]
    exact ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (initialUnitBlockMass_le_cutMass B Z z.2 γ z.1)) (by positivity)
  · rw [← lastone_height_product_moment hγ hν hIm]
    apply lintegral_mono_ae
    filter_upwards [heq] with z hz
    rw [hz]
    exact ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (twoSidedReflectionCutMass_le_mass B Z z.2 γ z.1)) (by positivity)

omit hγ hν

/-- A conditioned pair independent of the supplied lateral measure realizes exactly the
Williams model input law, on the product with the independent maximum carrier. -/
theorem lastone_williamsInput_law_on_given_space [IsProbabilityMeasure P] {μ : Measure ℝ} [SFinite μ] {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) {B : Ω → BrownianPath × BrownianPath} (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hZm : AEMeasurable Z P) (hInd : IndepFun B Z P) :
    (μ.prod P).map (fun z  =>
      (((z.1, negativeConditionedLastExitSegment z.1 (B z.2).2), (B z.2).1), Z z.2)) =
       (((μ.prod Q).map  fun z =>
        (z.1, negativeConditionedLastExitSegment z.1 z.2) ).prod Q).prod (P.map Z)  := by
  let  := hQ.2.1
  have hBm := aemeasurable_of_twoSidedConditioned hB
  let pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (B ω, Z ω)
  have hp : AEMeasurable pair P := hBm.prodMk hZm
  have hBlaw : P.map B = Q.prod Q := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hB.1.1 hB.2.1.1).mp hB.2.2
    have h1 := isNegativeConditionedBrownianLaw_eq ν hB.1.2 hQ
    have h2 := isNegativeConditionedBrownianLaw_eq ν hB.2.1.2 hQ
    simp_all
  let g : ℝ × Ω → ℝ ×  (BrownianPath × BrownianPath) × Measure ℝ  :=
    fun z => (z.1, pair z.2)
  let T : ℝ ×  (BrownianPath × BrownianPath) × Measure ℝ  →
      ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ := fun z =>
    (((z.1, negativeConditionedLastExitSegment z.1 z.2.1.2), z.2.1.1), z.2.2)
  have hT : Measurable T :=  ((measurable_fst.prodMk
    (measurable_lastExitSegment_joint.comp
      (measurable_fst.prodMk measurable_snd.fst.snd))).prodMk
        measurable_snd.fst.fst).prodMk measurable_snd.snd 
  change (μ.prod P).map (T ∘ g) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (by fun_prop),
    show (μ.prod P).map g = μ.prod _ by
      have heq : g =ᵐ[μ.prod P] Prod.map id (hp.mk pair) := by
        filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hp.ae_eq_mk]
          with z hz
        grind
      rw [Measure.map_congr heq]
      have hmap := Measure.map_prod_map μ P measurable_id hp.measurable_mk
      simp at hmap
      rw [← hmap, ← Measure.map_congr hp.ae_eq_mk], show P.map pair = (Q.prod Q).prod (P.map Z) by
      have h := (indepFun_iff_map_prod_eq_prod_map_map hBm hZm).mp hInd
      grind]
  let T : ℝ × BrownianPath → ℝ × StoppedBrownianPath := fun z =>
    (z.1, negativeConditionedLastExitSegment z.1 z.2)
  have hT  := measurable_fst.prodMk measurable_lastExitSegment_joint
  let R : ℝ ×  (BrownianPath × BrownianPath) × Measure ℝ  →
      ((ℝ × BrownianPath) × BrownianPath) × Measure ℝ := fun z =>
    (((z.1, z.2.1.2), z.2.1.1), z.2.2)
  have hR : MeasurePreserving R _ _ := ((MeasurePreserving.symm MeasurableEquiv.prodAssoc
                                                                                   (measurePreserving_prodAssoc μ Q Q)).prod (MeasurePreserving.id (Measure.map Z P))).comp ((MeasurePreserving.symm MeasurableEquiv.prodAssoc
                                                                                              (measurePreserving_prodAssoc ..)).comp ((MeasurePreserving.id μ).prod
                                                                                                           ((Measure.measurePreserving_swap  ).prod (MeasurePreserving.id _))))
  let F : ((ℝ × BrownianPath) × BrownianPath) × Measure ℝ →
      ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ :=
    Prod.map (Prod.map T id) id
  have hn : (((μ.prod Q).prod Q).prod (Measure.map Z P)).map F =
      (((μ.prod Q).map T).prod Q).prod (Measure.map Z P) := by
    have h1 := Measure.map_prod_map (μ.prod Q) Q hT measurable_id
    have h2 := Measure.map_prod_map ((μ.prod Q).prod Q) (Measure.map Z P)
      (hT.prodMap measurable_id) measurable_id
    simp at h1 h2
    grind
  change (μ.prod _).map (F ∘ R) = _
  rw [← Measure.map_map (by fun_prop) hR.measurable, hR.map_eq]
  assumption

include hγ hX hγ2 hM

/-- The genuine local equator GMC singular mass has critical small-power expectation `2`.
The source lateral projection and conditioned family are realized on the supplied space. -/
theorem lastone_origin_smallPower_limit :
    Tendsto (fun ν : ℝ =>
      (∫⁻ ω, localSingularMass M (fun _ => 1) 0 γ (Q γ - ν) ω ^ (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 2) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨A, hc, hA, hA0, hBp, hBn, hhalves, hZm, hAZ, hZ⟩ :=
    equatorGFF_lateral_GMC_decomposition     hX hγ hγ2 hM
  let Z : Ω → Measure ℝ := fun ω => lateralProjectedGMC γ (A ω) (M ω)
  obtain ⟨Bc, hBc⟩ := exists_reflectionData_family      ⟨hX, hM, A, hc, hA, hA0, hBp, hBn, hhalves, hZm, hAZ, ae_of_all P (fun _ => rfl)⟩ hZ
  let B : ℝ → Ω → BrownianPath × BrownianPath := fun ν => Bc (Q γ - ν)
  have hB ν (hν : 0 < ν) : IsTwoSidedConditionedBrownianProcess P (B ν) ν := by
    simpa using (hBc (Q γ - ν) (by linarith)).1
  have hInd ν (hν : 0 < ν)  :=
    (hBc (Q γ - ν) (by linarith)).2.2
  apply (show Tendsto (fun ν => (∫⁻ z , williamsMassFunctional γ (((z.1, negativeConditionedLastExitSegment z.1 (B ν z.2).2), (B ν z.2).1), Z z.2) ^ (ν / γ) ∂(brownianMaximumReferenceLaw ν).prod P).toReal) (𝓝[>] 0) (𝓝 2) by
      let  := hZ.2.2.1
      let I : ℝ → ℝ≥0∞ := fun ν => ∫⁻ ω, twoSidedReflectionMass γ (B ν) Z ω ^ (ν / γ) ∂P
      let J : ℝ → ℝ≥0∞ := fun ν => ∫⁻ ω, initialUnitBlockMass γ (B ν ω).1 (Z ω) ^ (ν / γ) ∂P
      let W : ℝ → ℝ≥0∞ := fun ν => ∫⁻ z ,
        williamsMassFunctional γ
          (((z.1, negativeConditionedLastExitSegment z.1 (B ν z.2).2),
            (B ν z.2).1), Z z.2) ^ (ν / γ)
              ∂(brownianMaximumReferenceLaw ν).prod P
      have he : Tendsto (fun ν  => ν / γ) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.div_const γ :
          Tendsto _ _ (𝓝 (0 / γ))).mono_left nhdsWithin_le_nhds
      have hunif := lastone_positiveDrift_uniform_moments   (Z := Z) 1 hγ B hZ (fun ν hν _ => hB ν hν) fun ν hν _ => hInd ν hν
      obtain ⟨u, hu, C, hC, hCbound⟩ := hunif.1
      have hsmall : ∀ᶠ ν in 𝓝[>] (0 : ℝ), 0 < ν ∧ ν < 1 ∧ ν / γ ≤ u := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
          he.eventually (eventually_le_nhds hu)] with ν hν heν
        grind
      have hbounds : ∀ᶠ ν in 𝓝[>] (0 : ℝ),
          2 * (J ν).toReal ≤ (W ν).toReal ∧ (W ν).toReal ≤ 2 * (I ν).toReal := by
        filter_upwards [hsmall] with ν hν
        have hIfin : I ν < ⊤ := by
          have hb : I ν ≤ 1 + C := (lintegral_mono fun ω => ennreal_rpow_le_one_add_rpow (div_pos hν.1 hγ).le hν.2.2).trans (Eq.trans_le (by simp) (add_le_add le_rfl (hCbound ν hν.1 hν.2.1.le)))
          exact lt_of_le_of_lt hb (ENNReal.add_lt_top.mpr ⟨by norm_num, hC⟩)
        have h2Ifin : (2 : _) * I ν ≠ ⊤ :=
          (ENNReal.mul_lt_top (by norm_num) hIfin).ne
        have hb := lastone_williamsModel_moment_bounds (P := P) (γ := γ) (ν := ν) (Z := Z) hγ hν.1 (aemeasurable_of_twoSidedConditioned (hB ν hν.1)) hZ.2.2.2.1 hZ.2.2.2.2.1
        change 2 * J ν ≤ W ν ∧ W ν ≤ 2 * I ν at hb
        have hlow := ENNReal.toReal_mono (ne_top_of_le_ne_top h2Ifin hb.2) hb.1
        have hupp := ENNReal.toReal_mono h2Ifin hb.2
        simp_all
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
     
      · simpa using (lastone_initialUnitBlock_smallPower_limit     1 hγ B hZ one_pos (fun ν hν _ => hB ν hν) (fun ν hν _ => hInd ν hν) he fun ν hν => div_pos hν hγ).const_mul 2
      · simpa using (lastone_brownian_smallPower_limit    hγ hγ2 B hZ hB hInd).const_mul 2
      · apply hbounds.mono <;> grind
      · apply hbounds.mono <;> grind).congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hBm := (aemeasurable_of_twoSidedConditioned (hB ν hν)).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := brownianMaximumReferenceLaw ν) (ν := P))
  have hWm := (measurable_williamsMassFunctional γ).comp_aemeasurable
    (((measurable_fst.aemeasurable.prodMk (measurable_lastExitSegment_joint.comp_aemeasurable
                               (measurable_fst.aemeasurable.prodMk hBm.snd))).prodMk hBm.fst).prodMk (hZ.2.2.2.1.comp_quasiMeasurePreserving
                                                              (Measure.quasiMeasurePreserving_snd  )))
  change AEMeasurable (fun z : ℝ × Ω => williamsMassFunctional γ
    (((z.1, negativeConditionedLastExitSegment z.1 (B ν z.2).2), (B ν z.2).1), Z z.2))
      _ at hWm
  congr 1
  rw [← lintegral_map' ENNReal.continuous_rpow_const.measurable.aemeasurable hWm, ← show P.map _ = ((brownianMaximumReferenceLaw ν).prod P).map _ by
      have hM0  := (gmc_atomless_at_zero_of_isGMCOf (P := P) (X := X) (γ := γ) (M := M) hγ hX hγ2 hM)
      have hB  := (hB ν hν)
      have hInd : IndepFun _ Z P := (hInd ν hν)
      let  := hZ.2.2.1
      let  :=
        isProbabilityMeasure_brownianMaximumReferenceLaw hν
      let D : Ω → BrownianPath := fun ω => radialPositiveHalf (A ω)
      have hmass :  localSingularMass M (fun _ => 1) 0 γ (Q γ - ν)  =ᵐ[P]
           fun ω => ∫⁻ t,  if 0 < t then ENNReal.ofReal
            (Real.exp (γ * (D ω (Real.toNNReal t) - ν * t))) else 0  ∂Z ω  := by
        filter_upwards [((ae_of_all P fun x => rfl) : ∀ᵐ ω ∂P, Z ω = lateralProjectedGMC ..), hM0] with ω hZω hMω
        change localSingularMass (fun _ : Unit => M ω) _ 0 γ _ () = _
        rw [origin_singular_mass_polar (γ := γ) hMω, ← hZω]
        apply lintegral_congr
        intro t
        by_cases ht : 0 < t
        · rw [ite_eq_left ht, ite_eq_left ht]
          have heval : D ω (Real.toNNReal t) = A ω t := by
            change A ω ((_ : ℝ≥0) : ℝ) = _
            rw [Real.coe_toNNReal t ht.le]
          grind
        grind
      let Qν := P.map fun ω => (((B ν) : Ω → BrownianPath × BrownianPath) ω).1
      have hsnd := (measurePreserving_snd (μ := brownianMaximumReferenceLaw ν) (ν := P)).quasiMeasurePreserving
      have hBm := (aemeasurable_of_twoSidedConditioned hB).comp_quasiMeasurePreserving hsnd
      rw [Measure.map_congr hmass, williams_polar_mass_law (P := P) (D := D) (Z := Z) (ν := ν) (Qν := Qν) γ (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) (radialPositiveHalf_map_isBrownian (P := P) (A := A) hA hBp) hZ (hAZ.comp continuous_radialPositiveHalf.measurable measurable_id) hν hB.1.2, ← lastone_williamsInput_law_on_given_space (P := P) (ν := ν) (Q := Qν) (B := ((B ν) : Ω → BrownianPath × BrownianPath)) (Z := Z) hB.1.2 hB hZ.2.2.2.1 hInd]
      exact AEMeasurable.map_map_of_aemeasurable
        (measurable_williamsMassFunctional γ).aemeasurable (((measurable_fst.aemeasurable.prodMk (measurable_lastExitSegment_joint.comp_aemeasurable
                                                                                      (measurable_fst.aemeasurable.prodMk hBm.snd))).prodMk hBm.fst).prodMk (hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd)), lintegral_map' ENNReal.continuous_rpow_const.measurable.aemeasurable (localSingularMass_aemeasurable     0 hX hγ hγ2 hM measurable_const _)]

end DOZZ.Proofs
