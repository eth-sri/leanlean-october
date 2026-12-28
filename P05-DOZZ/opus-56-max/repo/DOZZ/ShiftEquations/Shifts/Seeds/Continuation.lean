module

public import DOZZ.ShiftEquations.Reflection.RbarContinuity
public import DOZZ.ShiftEquations.DualR.Segment
import DOZZ.ShiftEquations.DualR.SegFactors
import DOZZ.ShiftEquations.FirstStrip.Closed
import DOZZ.FourPoint.Crossing.GammaHalfCrossing
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.Brownian.Reflection.RtheorIdentification
import DOZZ.Hypergeom.PhysicalRange
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.FourPoint.Diagonal.Assembly
import DOZZ.FourPoint.Reflected.Normalization
import DOZZ.Hypergeom.GaussConnectionMinus
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.Statements.Brownian.IsSourceLateralProjection
import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The ratio `gaussCoefficientRatio` of [KRV, (Fundrelation)] with complex arguments and complex
Gamma. -/
def gaussCoefficientRatioC (a b c : ℂ) : ℂ :=
  -(Complex.Gamma c ^ 2 * Complex.Gamma (1 - a) * Complex.Gamma (1 - b) *
      Complex.Gamma (a - c + 1) * Complex.Gamma (b - c + 1)) /
    (Complex.Gamma (2 - c) ^ 2 * Complex.Gamma (c - a) * Complex.Gamma (c - b) *
      Complex.Gamma a * Complex.Gamma b)

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {V : Set (Fin 3 → ℂ)} {P : Measure Ω}
  {f : (Fin 3 → ℂ) → ℂ} {M : Ω → Measure ℂ} (hVo : IsOpen V) {a : ℝ} (hf : DifferentiableOn ℂ f V)
  {t : ℂ} {G : ℂ → ℂ} {μ α b α₁ α₂ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {c α₃ : ℝ} (hμ : 0 < μ)
  (hfeq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → f (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
  (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ) {B : Ω → BrownianPath × BrownianPath}
  (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) {Z : Ω → Measure ℝ}

theorem gaussCoefficientRatioC_ofReal :
    gaussCoefficientRatioC a b c =  gaussCoefficientRatio a b c  := by
  unfold gaussCoefficientRatioC gaussCoefficientRatio
  push_cast [fun x =>
(Complex.Gamma_ofReal x).symm]
  ring

/-- The complex ratio `gaussCoefficientRatioC` is meromorphic along analytic parameter curves. -/
theorem meromorphicAt_gaussCoefficientRatioC_comp {fa fb fc : ℂ → ℂ} (ha : AnalyticAt ℂ fa t) (hb : AnalyticAt ℂ fb t) (hc : AnalyticAt ℂ fc t) :
    MeromorphicAt (fun t => gaussCoefficientRatioC (fa t) (fb t) (fc t)) t := by
  have hG (g : ℂ → ℂ) : AnalyticAt ℂ g t → MeromorphicAt (fun t => Complex.Gamma _) t := (meromorphicAt_complexGamma ).comp_analyticAt
  exact ((((((hG fc hc).fun_pow 2).fun_mul (hG _ (analyticAt_const.sub ha))).fun_mul (hG _ (analyticAt_const.sub hb))).fun_mul (hG _ (by fun_prop))).fun_mul (hG _ (by fun_prop))).fun_neg.fun_div
    ((((((hG _ (analyticAt_const.sub hc)).fun_pow 2).fun_mul (hG _ (hc.sub ha))).fun_mul (hG _ (hc.sub hb))).fun_mul (hG fa ha)).fun_mul (hG fb hb))

/-- The complex ratio `gaussCoefficientRatioC` is analytic at a parameter point
`0 < a < b < c < 1`. -/
theorem analyticAt_gaussCoefficientRatioC_comp {fa fb fc : ℂ → ℂ} (hfa : AnalyticAt ℂ fa t) (hfb : AnalyticAt ℂ fb t) (hfc : AnalyticAt ℂ fc t) (ha : fa t = a) (hb : fb t = b) (hc : fc t = c) (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hc1 : c < 1) :
    AnalyticAt ℂ (fun t => gaussCoefficientRatioC (fa t) (fb t) (fc t)) t := by
  have hΓ (g : ℂ → ℂ) (r : ℝ) : _ → _ → 0 < r →
AnalyticAt ℂ (fun t => Complex.Gamma (g t)) t := fun hg hgr hr => AnalyticAt.comp_of_eq (analyticAt_Gamma_ofReal_pos hr) hg hgr
  have hΓne (g : ℂ → ℂ) (r : ℝ) : g t = r → 0 < r → Complex.Gamma (g t) ≠ 0 := fun hgr hr => by
    rw [hgr]
    exact Complex.Gamma_ne_zero_of_re_pos (by assumption)
  have e2 : (fun t => 1 - fa t) t = (1 - a : ℝ) := by simp [ha]
  have e3 : (fun t => 1 - fb t) t = (1 - b : ℝ) := by simp [hb]
  have e4 : (fun t => fa t - fc t + 1) t = (a - c + 1 : ℝ) := by simp [ha, hc]
  have e5 : (fun t => fb t - fc t + 1) t = (b - c + 1 : ℝ) := by simp [hb, hc]
  have e6 : (fun t => 2 - fc t) t = (2 - c : ℝ) := by simp [hc]
  have e7 : (fun t => fc t - fa t) t = (c - a : ℝ) := by simp [ha, hc]
  have e8 : (fun t => fc t - fb t) t = (c - b : ℝ) := by simp [hb, hc]
  have p2 : (0 : ℝ) < 1 - a := by linarith
  have p3 : (0 : ℝ) < 1 - b := by linarith
  have p4 : (0 : ℝ) < a - c + 1 := by linarith
  have p5 : (0 : ℝ) < b - c + 1 := by linarith
  have p6 : (0 : ℝ) < 2 - c := by linarith
  have p7 : (0 : ℝ) < c - a := by linarith
  have p8 : (0 : ℝ) < c - b := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hden  :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (hΓne (fun t => 2 - fc t) _ e6 p6))
      (hΓne (fun t => fc t - fa t) _ e7 p7)) (hΓne (fun t => fc t - fb t) _ e8 p8))
      (hΓne fa a ha ha0)) (hΓne fb b hb hb0)
  unfold gaussCoefficientRatioC
  fun_prop

/-- The dual Gauss parameter `a` as an affine function of the complexified first charge. -/
def dualParamA (γ α₂ α₃ : ℝ) (z : ℂ) : ℂ :=
  (gaussParameterA γ (2 / γ) 0 α₂ α₃ : ℂ) + z / γ

/-- The dual Gauss parameter `b` as an affine function of the complexified first charge. -/
def dualParamB (γ α₂ α₃ : ℝ) (z : ℂ) : ℂ :=
  (gaussParameterB γ (2 / γ) 0 α₂ α₃ : ℂ) + z / γ

/-- The dual Gauss parameter `c` as an affine function of the complexified first charge. -/
def dualParamC (γ : ℝ) (z : ℂ) : ℂ :=
  (gaussParameterC γ (2 / γ) 0 : ℂ) + 2 * z / γ

theorem dualParamA_ofReal (hγ : γ ≠ 0) :
    dualParamA γ α₂ α₃ α₁ =  gaussParameterA γ (2 / γ) α₁ α₂ α₃  := by
  unfold dualParamA gaussParameterA
  push_cast
  ring

theorem dualParamB_ofReal (hγ : γ ≠ 0) :
    dualParamB γ α₂ α₃ α₁ =  gaussParameterB γ (2 / γ) α₁ α₂ α₃  := by
  unfold dualParamB gaussParameterB
  push_cast
  ring

theorem dualParamC_ofReal (hγ : γ ≠ 0) :
    dualParamC γ α₁ =  gaussParameterC γ (2 / γ) α₁  := by
  unfold dualParamC gaussParameterC
  push_cast
  ring

theorem differentiable_dualParamA : Differentiable ℂ (dualParamA γ α₂ α₃) := by
  unfold dualParamA
  fun_prop

theorem differentiable_dualParamB : Differentiable ℂ (dualParamB γ α₂ α₃) := by
  unfold dualParamB
  fun_prop

theorem differentiable_dualParamC : Differentiable ℂ (dualParamC γ) := by
  unfold dualParamC
  fun_prop

/-- The shifted triple `(z - 2/γ, α₂, α₃)` as a complex charge line. -/
def dualShiftedLine (γ α₂ α₃ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![z - 2 / γ, (α₂ : ℂ), (α₃ : ℂ)]

/-- The reflected triple `(2Q - z - 2/γ, α₂, α₃)` as a complex charge line. -/
def dualReflectedLine (γ α₂ α₃ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![2 * (Q γ : ℂ) - z - 2 / γ, (α₂ : ℂ), (α₃ : ℂ)]

theorem dualShiftedLine_ofReal :
    dualShiftedLine γ α₂ α₃ α₁ = complexifyNCharges ![α₁ - 2 / γ, α₂, α₃] := by
  simp [← vec3_ofReal, dualShiftedLine]

theorem dualReflectedLine_ofReal :
    dualReflectedLine γ α₂ α₃ α₁ =
      complexifyNCharges ![2 * Q γ - α₁ - 2 / γ, α₂, α₃] := by
  simp [← vec3_ofReal, dualReflectedLine]

theorem differentiable_dualShiftedLine :
    Differentiable ℂ (dualShiftedLine γ α₂ α₃) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · change Differentiable ℂ fun z : ℂ => z - 2 / _
    fun_prop
  · exact differentiable_const _
  · exact differentiable_const _

theorem differentiable_dualReflectedLine :
    Differentiable ℂ (dualReflectedLine γ α₂ α₃) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · change Differentiable ℂ fun z : ℂ => 2 * _ - z - 2 / _
    fun_prop
  · exact differentiable_const _
  · exact differentiable_const _

/-- The left side `C(z - 2/γ, α₂, α₃) r(z)`, from an extension `f` of the unit-volume structure
constant. -/
def dualReflLeft (f : (Fin 3 → ℂ) → ℂ) (γ μ α₂ α₃ : ℝ) (z : ℂ) : ℂ :=
  structureConstantH f γ μ (dualShiftedLine γ α₂ α₃ z) *
    gaussCoefficientRatioC (dualParamA γ α₂ α₃ z) (dualParamB γ α₂ α₃ z) (dualParamC γ z)

/-- The right side `R(z) C(2Q - z - 2/γ, α₂, α₃)`, from an extension `G` of `R̄`. -/
def dualReflRight (f : (Fin 3 → ℂ) → ℂ) (G : ℂ → ℂ) (γ μ α₂ α₃ : ℝ)
    (z : ℂ) : ℂ :=
  reflectionRFromBar γ μ G z * structureConstantH f γ μ (dualReflectedLine γ α₂ α₃ z)

include hγ

/-- Charges below `Q` with positive zero mode satisfy the extended Seiberg bounds. -/
theorem seeds_extendedSeiberg3_of_sExp_pos (h₁ : α₁ < Q γ) (h₂ : α₂ < Q γ) (h₃ : α₃ < Q γ) (hs : 0 < sExp γ α₁ α₂ α₃) :
    ExtendedSeiberg3 γ α₁ α₂ α₃ := by
  refine ⟨h₁, h₂, h₃, ?_⟩
  have h2γ  := div_pos two_pos hγ
  have hmin := lt_min (show (0 : ℝ) < 4 / γ ^ 2 by positivity)
    (lt_min (mul_pos h2γ (sub_pos.mpr h₁)) (lt_min (mul_pos h2γ (sub_pos.mpr h₂))
      (mul_pos h2γ (sub_pos.mpr h₃))))
  linarith

include hα₂ hα₃ hα hs

/-- On the interval `2Q + 2/γ - α₂ - α₃ < α < Q`, the shifted triple is ordinary Seiberg. -/
theorem seeds_shifted_triple :
    0 < sExp γ (α - 2 / γ) α₂ α₃ ∧ ExtendedSeiberg3 γ (α - 2 / γ) α₂ α₃ := by
  have hpos : 0 < sExp γ (α - _) α₂ α₃ := div_pos (by linarith) hγ
  have h2γ  := div_pos two_pos hγ
  grind [seeds_extendedSeiberg3_of_sExp_pos]

include hγ2 in
/-- On the same interval, the reflected triple is ordinary Seiberg. -/
theorem seeds_reflected_triple :
    0 < sExp γ (2 * Q γ - α - 2 / γ) α₂ α₃ ∧ ExtendedSeiberg3 γ (2 * Q γ - α - 2 / γ) α₂ α₃ := by
  have hhalf : γ / 2 < 2 / γ := by
    gcongr
  have hQ : Q γ = γ / 2 + 2 / γ := by unfold Q; ring
  have hpos : 0 < sExp γ (2 * Q γ - α - _) α₂ α₃ := div_pos (by linarith) hγ
  grind [seeds_extendedSeiberg3_of_sExp_pos]

include hμ hfeq

/-- The left side at a real charge of the interval. -/
theorem dualReflLeft_ofReal :
    dualReflLeft f γ μ α₂ α₃ α =
      (structureConstant P M γ μ (α - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α α₂ α₃)
          (gaussParameterB γ (2 / γ) α α₂ α₃) (gaussParameterC γ (2 / γ) α) : ℝ) := by
  unfold dualReflLeft
  rw [dualShiftedLine_ofReal, structureConstantH_complexify hμ (hfeq _ (seeds_shifted_triple hγ hα₂ hα₃ hα hs).2),
    dualParamA_ofReal hγ.ne', dualParamB_ofReal hγ.ne', dualParamC_ofReal hγ.ne',
    gaussCoefficientRatioC_ofReal, Complex.ofReal_mul]
  rfl

include hγ2

/-- The right side at a real charge of the interval, for the witness of `G`. -/
theorem dualReflRight_ofReal (hG : G α =  reflectionBarR P γ α B Z ) :
    dualReflRight f G γ μ α₂ α₃ α =
      (reflectionR P γ μ α B Z * structureConstant P M γ μ (2 * Q γ - α - 2 / γ) α₂ α₃ :
        ℝ) := by
  unfold dualReflRight
  rw [reflectionRFromBar_ofReal hμ hG, dualReflectedLine_ofReal,
    structureConstantH_complexify hμ (hfeq _ (seeds_reflected_triple hγ hγ2 hα₂ hα₃ hα hs).2), Complex.ofReal_mul]
  rfl

omit hγ hα₂ hα₃ hα hs hγ2 hfeq

/-- The continued reflection coefficient is analytic where `G` is and `Γ` is analytic at
`-p(z)`. -/
theorem analyticAt_reflectionRFromBar {z : ℂ} (hG : AnalyticAt ℂ G z) (hΓ : AnalyticAt ℂ Complex.Gamma (-reflectionExponentC γ z)) :
    AnalyticAt ℂ (reflectionRFromBar γ μ G) z := by
  have hp : AnalyticAt ℂ (reflectionExponentC γ) z := by
    unfold reflectionExponentC
    fun_prop
  have hμs  := Complex.ofReal_mem_slitPlane.mpr hμ
  show AnalyticAt ℂ (fun w => μ ^ reflectionExponentC .. *
    Complex.Gamma (-reflectionExponentC ..) * reflectionExponentC .. * G w) z
  fun_prop

omit hμ

/-- A positive zero mode is not a pole of `Γ`. -/
theorem seeds_sExpC_ne_neg_nat {γ a b c : ℝ} (hs : 0 < sExp γ a b c) (n : ℕ) :
    sExpC γ (complexifyNCharges ![a, b, c]) ≠ -n := by
  intro hn
  rw [sExpC_complexify] at hn
  have hn' : sExp γ a b c = _ := (by exact_mod_cast hn : _ = -(n : ℝ))
  grind

include hμ hVo hf

/-- The left side is meromorphic on the preimage of the holomorphy domain of `f`. -/
theorem meromorphicOn_dualReflLeft :
    MeromorphicOn (dualReflLeft f γ μ α₂ α₃) (dualShiftedLine γ α₂ α₃ ⁻¹' V) := by
  intro z hz
  show MeromorphicAt (fun z => structureConstantH .. *
    gaussCoefficientRatioC (dualParamA ..) (dualParamB ..) (dualParamC ..)) z
  exact (meromorphicOn_structureConstantH_comp  hVo hf hμ
(differentiable_dualShiftedLine   ) z hz).fun_mul (meromorphicAt_gaussCoefficientRatioC_comp
           ((differentiable_dualParamA   ).analyticAt z)
           ((differentiable_dualParamB   ).analyticAt z)
           ((differentiable_dualParamC ).analyticAt z))

/-- The right side is meromorphic where `G` is and on the preimage of the holomorphy domain. -/
theorem meromorphicOn_dualReflRight {W : Set ℂ} (hG : MeromorphicOn G W) :
    MeromorphicOn (dualReflRight f G γ μ α₂ α₃) (dualReflectedLine γ α₂ α₃ ⁻¹' V ∩ W) := by
  intro z hz
  show MeromorphicAt (fun z => reflectionRFromBar .. *
    structureConstantH ..) z
  exact (meromorphicOn_reflectionRFromBar  hμ hG z hz.2).fun_mul (meromorphicOn_structureConstantH_comp  hVo hf hμ
           (differentiable_dualReflectedLine   ) z hz.1)

omit hVo hf

include hγ hα₂ hα₃ hγ2

/-- **Continuation of the dual reflection identity in the first charge.** For fixed spectators below
`Q`, the identity `C(α₁ - 2/γ, α₂, α₃) r(α₁) = R(α₁) C(2Q - α₁ - 2/γ, α₂, α₃)` near `Q` (`hnear`)
extends to every `α₁ < Q` with `α₁ + α₂ + α₃ > 2Q + 2/γ`, for every witness of `R(α₁)`. -/
theorem dual_reflection_identity_continuation {X : Ω → Distr} (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hnear : ∀ α₁ , α₁ < Q γ → Q γ - α₁ < dualSeedWindow γ →
      2 * Q γ + 2 / γ < α₁ + α₂ + α₃ →
      ∀ B Z,
        IsReflectionData P γ α₁ B Z →
        structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
            gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
              (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
          reflectionR P γ μ α₁ B Z *
            structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃) (hα₁ : α₁ < Q γ) (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃) (hB : IsReflectionData P γ α₁ B Z) :
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
          (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
  set a₀ : ℝ := 2 * Q γ + 2 / γ - α₂ - α₃ with ha₀_def
  have ha₀ : a₀ < α₁ := by linarith
  have hint : ∀ y : ℝ, a₀ < y → 2 * Q γ + 2 / γ < y + α₂ + α₃ := fun y hy => by
    linarith
  have hhalf : γ / 2 < 2 / γ := by
    gcongr
  obtain ⟨V, hVo, hVmem, f, hf, hfeq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  obtain ⟨B', Z', -, hB', VR, hVRo, hVRmem, fR, -, -, hGd, hGval⟩ :=
    reflectionBarR_holomorphic_representation_of_crossing hγ hγ2 hX hM (fun μ' α' ε α hμ' h1 h2 h3 h4 h5 =>
        (gammaHalf_crossing hγ hX hμ' hM hγ2 h1 h2 h3 h4 h5).2) (Ioo a₀ (Q γ)) fun y hy =>
⟨by grind, hy.2⟩
  have hw : 0 < dualSeedWindow γ := by
      unfold dualSeedWindow
      nlinarith
  set m : ℝ := max a₀ (Q γ - dualSeedWindow γ) with hm
  have hmQ : m < Q γ := max_lt (by linarith) (by linarith)
  set x₀ : ℝ := (m + Q γ) / 2 with hx₀
  have hx₀m : m < x₀ := by linarith
  have hx₀Q : x₀ < Q γ := by linarith
  have hx₀a : a₀ < x₀ := lt_of_le_of_lt (le_max_left _ _) hx₀m
  set U : Set ℂ := segC x₀ α₁ ⁻¹' (dualShiftedLine γ α₂ α₃ ⁻¹' V ∩
    (dualReflectedLine γ α₂ α₃ ⁻¹' V ∩ VR)) with hU
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := by
    intro t ht0 ht1
    obtain ⟨h1, h2⟩ := (show ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      a₀ < x₀ + t * (α₁ - x₀) ∧ x₀ + t * (α₁ - x₀) < Q γ by
        intro t ht0 ht1
        refine ⟨?_, add_mul_sub_lt_of_lt hx₀Q hα₁ ht0 ht1⟩
        have h := add_mul_sub_lt_of_lt (c := -a₀) (x := -x₀) (y := -α₁) (by linarith)
          (by linarith) ht0 ht1
        linarith) t ht0 ht1
    show segC x₀ α₁ (t : ℂ) ∈ dualShiftedLine γ α₂ α₃ ⁻¹' V ∩
      (dualReflectedLine γ α₂ α₃ ⁻¹' V ∩ VR)
    rw [segC_ofReal]
    refine ⟨?_, ?_, hVRmem _ ⟨h1, h2⟩⟩
    · show dualShiftedLine γ α₂ α₃ _ ∈ V
      rw [dualShiftedLine_ofReal]
      exact hVmem _ (seeds_shifted_triple hγ hα₂ hα₃ h2 (hint _ h1)).2
    · show dualReflectedLine γ α₂ α₃ _ ∈ V
      rw [dualReflectedLine_ofReal]
      exact hVmem _ (seeds_reflected_triple hγ hγ2 hα₂ hα₃ h2 (hint _ h1)).2
  have hF₁ : MeromorphicOn (fun t => dualReflLeft f γ μ α₂ α₃ (segC x₀ α₁ t)) U :=
    fun t ht => (meromorphicOn_dualReflLeft (α₂ := α₂) (α₃ := α₃) hVo hf (γ := γ) hμ _ ht.1).comp_analyticAt  (analyticAt_segC x₀ α₁ t)
  have hF₂ : MeromorphicOn (fun t => dualReflRight f (fun z => rbarCoefficient γ z * fR z)
      γ μ α₂ α₃ (segC x₀ α₁ t)) U :=
    fun t ht => (meromorphicOn_dualReflRight (α₂ := α₂) (α₃ := α₃) (γ := γ) hVo hf hμ (fun z hz =>
         (hGd.analyticAt (hVRo.mem_nhds hz)).meromorphicAt) _ ht.2).comp_analyticAt  (analyticAt_segC x₀ α₁ t)
  -- agreement near the start, inside the window
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, dualReflLeft f γ μ α₂ α₃ (segC x₀ α₁ t) =
      dualReflRight f (fun z => rbarCoefficient γ z * fR z) γ μ α₂ α₃
        (segC x₀ α₁ t) := by
    filter_upwards [eventually_segC_mem _ _ isOpen_Ioo (show x₀ ∈ Ioo m (Q γ) from ⟨hx₀m, hx₀Q⟩)] with t ht
    obtain ⟨hym, hyQ⟩ := ht
    have hya : a₀ < x₀ + t * (α₁ - x₀) := lt_of_le_of_lt (le_max_left _ _) hym
    rw [segC_ofReal, dualReflLeft_ofReal hγ hμ hfeq hα₂ hα₃ hyQ (hint _ hya),
      dualReflRight_ofReal hγ hγ2 hμ hfeq hα₂ hα₃ hyQ (hint _ hya) (hGval _ ⟨hya, hyQ⟩),
      hnear _ hyQ (by
        have := lt_of_le_of_lt (le_max_right _ _) hym
        linarith) (hint _ hya) (B' _) Z' (hB' _ ⟨hya, hyQ⟩)]
  -- analyticity at the target
  have hmain := eq_at_one_of_segment hseg hF₁ hF₂ hstart (AnalyticAt.comp_of_eq (show AnalyticAt ℂ (dualReflLeft f γ μ α₂ α₃) (α₁ : ℂ) by
      obtain ⟨hspos, hES⟩ := seeds_shifted_triple hγ hα₂ hα₃ hα₁ hs
      have h1  :=
        analyticAt_structureConstantH_comp hVo hf hμ (differentiable_dualShiftedLine (γ := γ) (α₂ := α₂) (α₃ := α₃))
          (by rw [dualShiftedLine_ofReal]; exact hVmem _ hES)
          (by rw [dualShiftedLine_ofReal]; exact seeds_sExpC_ne_neg_nat hspos)
      obtain ⟨ha0, hab, hbc, hc1, -⟩ :=
        gauss_physical_parameter_range hγ hγ2 (Or.inr rfl) hs hα₁ hα₂ hα₃
      have h2 := analyticAt_gaussCoefficientRatioC_comp
        ((differentiable_dualParamA (γ := γ) (α₂ := α₂) (α₃ := α₃)).analyticAt α₁)
        ((differentiable_dualParamB (γ := γ) (α₂ := α₂) (α₃ := α₃)).analyticAt α₁)
        ((differentiable_dualParamC (γ := γ)).analyticAt α₁)
        (dualParamA_ofReal (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hγ.ne') (dualParamB_ofReal (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hγ.ne')
        (dualParamC_ofReal (α₁ := α₁) hγ.ne') ha0 hab hbc hc1
      show AnalyticAt ℂ (fun z => structureConstantH f γ μ (dualShiftedLine γ α₂ α₃ z) *
        gaussCoefficientRatioC (dualParamA γ α₂ α₃ z) (dualParamB γ α₂ α₃ z) (dualParamC γ z)) _
      fun_prop)
                                                            (analyticAt_segC x₀ α₁ 1) (segC_one x₀ α₁)) (AnalyticAt.comp_of_eq (show AnalyticAt ℂ (dualReflRight f (fun z => rbarCoefficient γ z * fR z) γ μ α₂ α₃) (α₁ : ℂ) by
      obtain ⟨hspos, hES⟩ := seeds_reflected_triple hγ hγ2 hα₂ hα₃ hα₁ hs
      have hp0 : 0 < reflectionExponent γ α₁ := by
        unfold reflectionExponent
        positivity
      have hp1 : reflectionExponent γ α₁ < 1 := by
        unfold reflectionExponent
        rw [div_lt_one hγ]
        have hQ : Q γ = 2 / γ + γ / 2 := by rfl
        linarith
      have h1 := analyticAt_reflectionRFromBar hμ (DifferentiableOn.analyticAt hGd (IsOpen.mem_nhds hVRo (hVRmem α₁ ⟨ha₀, hα₁⟩))) (by
          rw [reflectionExponentC_ofReal, ← Complex.ofReal_neg]
          exact analyticAt_Gamma_ofReal_neg_one_lt (by linarith) (by linarith))
      have h2  :=
        analyticAt_structureConstantH_comp hVo hf hμ (differentiable_dualReflectedLine (γ := γ) (α₂ := α₂) (α₃ := α₃))
          (by rw [dualReflectedLine_ofReal]; exact hVmem _ hES)
          (by rw [dualReflectedLine_ofReal]; exact seeds_sExpC_ne_neg_nat hspos)
      show AnalyticAt ℂ (fun z => reflectionRFromBar γ μ (fun z => rbarCoefficient γ z * fR z) z *
        structureConstantH f γ μ (dualReflectedLine γ α₂ α₃ z)) _
      fun_prop)
                                                                                                           (analyticAt_segC x₀ α₁ 1) (segC_one x₀ α₁))
  simp only [segC_one] at hmain
  rw [dualReflLeft_ofReal hγ hμ hfeq hα₂ hα₃ hα₁ hs,
    dualReflRight_ofReal hγ hγ2 hμ hfeq hα₂ hα₃ hα₁ hs (hGval _ ⟨ha₀, hα₁⟩)] at hmain
  rw [Complex.ofReal_injective hmain, reflectionR_eq_of_isReflectionData hB μ (hB' _ ⟨ha₀, hα₁⟩)]

end DOZZ.Proofs
