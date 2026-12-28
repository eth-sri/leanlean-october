module

public import DOZZ.ShiftEquations.DualR.Limits
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Brownian.Reflection.PositiveFinite
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.DualR.DualL
import DOZZ.DOZZAlgebra.FormulaShiftB
public import DOZZ.ShiftEquations.Reflection.RbarContinuity
public import DOZZ.ShiftEquations.DualR.Product
import DOZZ.ShiftEquations.Gluing.BandNear
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.Statements.FourPoint.DualCrossingL
import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.Complex.Basic
import DOZZ.GMC.SharpMoments.CutoffConvergence
import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.GMC.SharpMoments.SeibergMomentBound
import DOZZ.Brownian.Reflection.LastCut
import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.ShiftEquations.FirstStrip.Closed
public import DOZZ.ShiftEquations.Gluing.ReflectedWrapper
import DOZZ.Brownian.Reflection.MomentAssembly
import DOZZ.Brownian.Reflection.Moments
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.Coupling.GridIdentification
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import DOZZ.Brownian.ReflectionJointInputLaw
import DOZZ.Brownian.Reflection.Entrance
import DOZZ.Brownian.Reflection.MassBlocks
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.FourPoint.Crossing.GammaHalfCrossing
import DOZZ.GMC.Assembly.AdmissibleGMC
import DOZZ.Roots.ChargeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Irrational

public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- `Γ` has no pole at `-ν(γ) = 1 - 4/γ²` when `γ²` is irrational. -/
theorem reflectionExponent_gamma_ne {γ : ℝ} (hγ : 0 < γ) (hγirr : Irrational (γ ^ 2))
    (m : ℕ) : -reflectionExponent γ γ ≠ -m := by
  intro h
  have he : reflectionExponent γ γ = m := by linarith
  unfold reflectionExponent Q at he
  apply hγirr
  refine ⟨4 / (m + 1), ?_⟩
  push_cast
  grind

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (M : Ω → Measure ℂ)
  {γ H μ : ℝ} (q : ℝ) (hγ : 0 < γ) (lo : ℝ) (hγirr : Irrational (γ ^ 2)) {R : ℂ → ℂ} (hγ2 : γ < 2)
  (hi : ℝ) {hR : ℝ} (hX : IsEquatorGFF P X) (hhR : 0 < hR) (hμ : 0 < μ) (hM : IsGMCOf P X γ M)
  (hRm : MeromorphicOn R (horizontalStrip hR)) {BR : ℝ → Ω → BrownianPath × BrownianPath}
  {ZR : Ω → Measure ℝ} (Z : Ω → Measure ℝ)

include hγ hγirr hγ2 hhR hμ hRm in
/-- **The meromorphic representative is analytic at `γ`.** -/
theorem analyticAt_reflection_gamma (hBarRRepresentation : ∀ I , IsCompact I → (∀ α ∈ I, γ / 2 < α ∧ α < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V , IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f , DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f α = (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
               ∀ α ∈ I, rbarCoefficient γ α * f α =
                 reflectionBarR P γ α (B α) Z  ) (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR) (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR ) :
    AnalyticAt ℂ R γ := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  have hγQ : γ < Q γ := by linarith
  refine analyticAt_of_meromorphicAt_of_tendsto_ofReal (hRm _ (ofReal_mem_horizontalStrip hhR γ))
    ?_
  have ht : Tendsto (fun α : ℝ => reflectionR P γ μ α (BR α) ZR) (𝓝 γ) (𝓝 (reflectionR P γ μ γ (BR γ) ZR)) := by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have hγh : γ / 2 < 2 / γ := by
        gcongr
      set δ : ℝ := min (γ / 4) ((Q γ - γ) / 2) with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ _ := min_le_left _ _
      have hδ2 : δ ≤ _ := min_le_right _ _
      set I : Set ℝ := Icc (γ - δ) (γ + δ) with hI
      have hIdom : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ := fun α hα =>
        ⟨by grind, by grind⟩
      obtain ⟨B, Z, -, hBd, V, hV, hIV, f, -, -, hgd, hgv⟩ := hBarRRepresentation I isCompact_Icc hIdom
      have hγI : γ ∈ I := ⟨by linarith, by linarith⟩
      have hp : Continuous (reflectionExponent γ) := by
        unfold reflectionExponent
        fun_prop
      unfold reflectionR
      exact (((continuous_const.rpow hp fun _ => Or.inl hμ.ne').continuousAt.tendsto.mul (ContinuousAt.comp (f := fun α : ℝ => -reflectionExponent γ α) (x := γ)
                                               (Real.differentiableAt_Gamma (reflectionExponent_gamma_ne hγ hγirr)).continuousAt 
                                              hp.neg.continuousAt).tendsto).mul hp.continuousAt.tendsto).mul (by
          have hval : ∀ α ∈ I, reflectionBarR P γ α (BR α) ZR =
              (rbarCoefficient γ α * f α).re := fun α hα => by
            rw [hgv α hα, Complex.ofReal_re]
            exact reflectionBarR_eq_of_isReflectionData (hBd α hα) (hBR α (hIdom α hα).1 (hIdom α hα).2)
          rw [hval γ hγI]
          exact ((Complex.continuous_re.continuousAt.tendsto).comp
                   ((hgd.differentiableAt (hV.mem_nhds (hIV γ hγI))).continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto)).congr' (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun α hα => (hval α hα).symm))
  have htc := (Complex.continuous_ofReal.tendsto _).comp ht
  rw [hRv γ (by linarith) hγQ]
  refine (htc.mono_left nhdsWithin_le_nhds).congr' ?_
  have hJ : Ioo (γ / 2) _ ∈ _ := Ioo_mem_nhds (by linarith) hγQ
  filter_upwards [nhdsWithin_le_nhds hJ] with α hα
  grind

/-- `l(x) l(1 - x) = 1` off the integers. -/
theorem lFun_mul_lFun_one_sub_eq_one {x : ℂ} (h₁ : Complex.Gamma x ≠ 0)
    (h₂ : Complex.Gamma (1 - x) ≠ 0) : lFun x * lFun (1 - x) = 1 := by
  unfold lFun
  grind

include hγ hγirr hγ2

/-- **The dual shift of `R` at `ε = γ/2 - θ`** from the product identity and the inversion. -/
theorem dualShift_of_product {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4) (hprod : R (γ / 2 - θ : ℝ) * R (Q γ + θ : ℝ) * 2 =
       -(1 / γ) * lFun (dualArg₁ γ (γ / 2 - θ : ℝ)) * lFun (1 + 4 / γ ^ 2) *
        (lFun (1 - 2 * θ / γ))⁻¹  *
      (2 * (μ * Real.pi) * R γ /
        (γ * (lFun (- γ ^ 2  / 4) * lFun (γ ^ 2 / 4)))) *  -4 ) (hinv : R (Q γ + θ : ℝ) * R (Q γ - θ : ℝ) = 1) (hg₁ : ∀ n : ℕ, dualArg₁ γ (γ / 2 - θ : ℝ) ≠ -n) :
    R (γ / 2 - θ : ℝ) =
      -(γ ^ 2 / 4 * (μ * Real.pi) * R γ) * R ((γ / 2 - θ : ℝ) + 2 / γ) /
        (lFun (-4 / γ ^ 2) * lFun (2 * (γ / 2 - θ : ℝ) / γ) *
          lFun (2 + 4 / γ ^ 2 - 2 * (γ / 2 - θ : ℝ) / γ)) := by
  have hγc  := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  set ε : ℂ := ((γ / 2 - θ : ℝ) : ℂ) with hε
  -- the shifted point
  set X : ℂ := lFun _ with hX
  have hXA : X * lFun (1 + 4 / γ ^ 2) = 1 := by
    have h := lFun_mul_lFun_one_sub_eq_one 
      (Complex.Gamma_ne_zero (show ∀ (n : ℕ),  -4 / (γ : ℂ) ^ 2  ≠ -(n : ℂ) by
        intro n hn
        have hr : (4 / γ ^ 2 : ℝ) = (n : ℂ) := by
          push_cast
          grind
        have hr' : 4 / γ ^ 2 = n := by exact_mod_cast hr
        apply hγirr
        refine ⟨4 / n, ?_⟩
        push_cast
        grind))
      (by
        rw [show (1 : ℂ) - -4 / (γ : ℂ) ^ 2 = ((1 + 4 / γ ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.Gamma_ne_zero fun n => by
         intro hn
         have hr :  1 + 4 / γ ^ 2  = -n := by exact_mod_cast hn
         have : (0 : ℝ) < 1 + 4 / γ ^ 2 := by positivity
         linarith)
    grind
  have hX0  := left_ne_zero_of_mul_eq_one hXA
  -- `l(2(ε - Q)/γ) l(2 + 4/γ² - 2ε/γ) = 1`
  set Y : ℂ := lFun (2 + 4 / γ ^ 2 - 2 * ε / γ) with hY
  have hY1 : 1 - dualArg₁ γ ε = 2 + 4 / γ ^ 2 - 2 * ε / γ := by
    unfold dualArg₁
    rw [hQ]
    push_cast
    grind
  have hl₁Y : lFun (dualArg₁ γ ε) * Y = 1 := by
    have hpos : (0 : ℝ) < 1 + 4 / γ ^ 2 + 2 * θ / γ := by positivity
    have h := lFun_mul_lFun_one_sub_eq_one  (Complex.Gamma_ne_zero hg₁)
      (by
        rw [hY1, show 2 + 4 / γ ^ 2 - 2 * ε / γ = (1 + 4 / γ ^ 2 + 2 * θ / γ : ℝ) by
          rw [hε]; push_cast; grind]
        refine Complex.Gamma_ne_zero fun n hn => ?_
        have hr :  1 + 4 / γ ^ 2 + 2 * θ / γ  = -n := by exact_mod_cast hn
        grind)
    grind
  have hY0  := right_ne_zero_of_mul_eq_one hl₁Y
  -- `l(γ²/4) l(-γ²/4) = -16/γ⁴`
  have hB : lFun (1 - 2 * θ / γ) = lFun (2 * ε / γ) := by
    congr 1
    rw [hε]
    push_cast
    field_simp
  have hB0 : lFun (2 * ε / γ) ≠ 0 := by
    rw [← hB, show (1 : ℂ) - 2 * θ / γ = (1 - 2 * θ / γ : ℝ) by simp]
    have hθγ : 2 * θ / γ < 1 / 2 := by
      rw [div_lt_iff₀ hγ]
      linarith
    have hθγ' : 0 < 2 * θ / γ := by positivity
    refine lFun_ne_zero (ofReal_ne_neg_nat_of_mem (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
      ?_
    rw [show (1 : ℂ) - (1 - 2 * θ / γ : ℝ) = (2 * θ / γ : ℝ) by simp]
    apply ofReal_ne_neg_nat_of_mem <;> grind
  -- assemble
  rw [show R ε = R ε * R (Q γ + θ : ℝ) * R (Q γ - θ : ℝ) by grind, show R ε * R _ =  R ε * R (Q γ + θ : ℝ) * 2  / 2 by ring, hprod,
    show ε + 2 / γ = ((Q γ - θ : ℝ) : ℂ) by
      rw [hε, hQ]
      push_cast
      ring, ← hB, eq_inv_of_mul_eq_one_right hXA, eq_inv_of_mul_eq_one_left hl₁Y, show lFun _ * lFun _ = -16 / γ ^ 4 by
      have hq :  (γ : ℂ) ^ 2 / 4  ≠ 0 := div_ne_zero (by positivity) (by norm_num)
      have h := lFun_mul_neg hq (by
          rw [show (γ : ℂ) ^ 2 / 4 = ((γ ^ 2 / 4 : ℝ) : ℂ) by simp]
          refine Complex.Gamma_ne_zero fun n hn => ?_
          have hr :  γ ^ 2 / 4  = -n := by exact_mod_cast hn
          have : (0 : ℝ) < γ ^ 2 / 4 := by positivity
          linarith) (by
          rw [show -((γ : ℂ) ^ 2 / 4) = ((-(γ ^ 2 / 4) : ℝ) : ℂ) by simp]
          exact Complex.Gamma_ne_zero (ofReal_ne_neg_nat_of_mem (Or.inl ⟨by nlinarith, by
            nlinarith⟩)))
      grind, hB]
  field_simp
  ring

include hhR hμ hRm hX hM in
/-- **The dual shift at generic points below `γ/2`.** -/
theorem dualShift_eventually (hSeed : ∀ α ε α' , α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα , ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
       Q γ - η < α₂ ∧ α₂ < Q γ  →  Q γ - η < α₃ ∧ α₃ < Q γ  →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2) ) (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR) (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR ) (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) = -(μ * Real.pi) * R z /
        (lFun (- γ ^ 2  / 4) * lFun (γ * z / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * z / 2))) (hRγ : AnalyticAt ℂ R γ) {h₅ : ℝ} (hh₅ : 0 < h₅) {R₅ : ℂ → ℂ} (hR₅m : MeromorphicOn R₅ (horizontalStrip h₅)) {B₅ : ℝ → Ω → BrownianPath × BrownianPath} {Z₅ : Ω → Measure ℝ} (hB₅ : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B₅ α) Z₅) (hR₅v : ∀ α , γ / 2 < α → α < Q γ → R₅ α =  reflectionR P γ μ α (B₅ α) Z₅ ) (hinv : ∀ᶠ z in codiscrete ℂ, R₅ z * R₅ (2 * Q γ - z) = 1) :
    ∀ᶠ u  in 𝓝[≠] 0, R (γ / 2 - (γ / 8 + u) : ℝ) =
      -(γ ^ 2 / 4 * (μ * Real.pi) * R γ) *
        R ((γ / 2 - (γ / 8 + u) : ℝ) + 2 / γ) /
          (lFun (-4 / γ ^ 2) * lFun (2 * (γ / 2 - (γ / 8 + u) : ℝ) / γ) *
            lFun (2 + 4 / γ ^ 2 - 2 * (γ / 2 - (γ / 8 + u) : ℝ) / γ)) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  set h' : ℝ := min hR h₅ with hh'
  have hh'0  := lt_min hhR hh₅
  have hgerm : ∀ w ∈ horizontalStrip h', R =ᶠ[𝓝[≠] w] R₅ := by
    intro w hw
    set x₀ : ℝ := (γ / 2 + Q γ) / 2 with hx₀
    have hx₀1 : γ / 2 < x₀ := by linarith
    have hx₀2 : x₀ < Q γ := by linarith
    exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently (hRm.mono_set  fun z hz =>
                        lt_of_lt_of_le (show _ < h' from hz) (min_le_left _ _) )
      (hR₅m.mono_set  fun z hz =>
lt_of_lt_of_le (show _ < h' from hz) (min_le_right _ _) ) (isPreconnected_horizontalStrip (h := h'))
      (ofReal_mem_horizontalStrip hh'0 x₀) hw
      ((tendsto_ofReal_nhdsNE x₀).frequently (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
                                                      (Ioo_mem_nhds hx₀1 hx₀2) fun t ht => by
                                                        grind [reflectionR_eq_of_isReflectionData])).frequently)
  -- the generic conditions
  have e7 : ∀ᶠ u  in 𝓝[≠] 0,
      ∀ n : ℕ, dualArg₁ γ (γ / 2 - γ / 8 + u *  -1  : ℝ) ≠ -n := by
    filter_upwards [ eventually_ofReal_affine (x₀ := γ / 2 - γ / 8) (s := -1) (by norm_num)
             ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp (eventually_affine_ne_neg_nat (c := 2 / (γ : ℂ)) (d := -(2 * Q γ / γ))
                                                             (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne')))) _) ] with u hu n
    rw [show dualArg₁ γ _ =
        2 / γ * (γ / 2 - γ / 8 + u *  -1  : ℝ) + -(2 * Q γ / γ) by
        unfold dualArg₁
        ring]
    exact hu n
  filter_upwards [(eventually_ofReal_affine (by norm_num)
                     (hRm _ (ofReal_mem_horizontalStrip hhR _)).eventually_analyticAt : ∀ᶠ u  in 𝓝[≠] 0, AnalyticAt ℂ R (γ / 2 - γ / 8 + u *  -1  : ℝ)),  eventually_ofReal_affine one_ne_zero
                         (hRm _ (ofReal_mem_horizontalStrip hhR _)).eventually_analyticAt , (eventually_ofReal_affine (by norm_num)
                                                                                               (hRm _ (ofReal_mem_horizontalStrip hhR _)).eventually_analyticAt : ∀ᶠ u  in 𝓝[≠] 0, AnalyticAt ℂ R (Q γ - γ / 8 + u *  -1  : ℝ)),  eventually_ofReal_affine one_ne_zero
                                 (hR₅m _ (ofReal_mem_horizontalStrip hh₅ _)).eventually_analyticAt , (eventually_ofReal_affine (by norm_num)
                                                                                                        (hR₅m _ (ofReal_mem_horizontalStrip hh₅ _)).eventually_analyticAt : ∀ᶠ u  in 𝓝[≠] 0, AnalyticAt ℂ R₅ (Q γ - γ / 8 + u *  -1  : ℝ)),  eventually_ofReal_affine  one_ne_zero
                                                                                                            ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hinv) _) , e7, (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)) : ∀ᶠ u  in 𝓝[≠] 0, u ∈ Ioo (-(γ / 16)) (γ / 16))] with u a1 a2 a3 a4 a5 a6 a7 a8
  set θ : ℝ := γ / 8 + u with hθ
  have hθ₁ : 0 < θ := by rw [hθ]; linarith [a8.1]
  have hθ₂ : θ < γ / 4 := by rw [hθ]; linarith [a8.2]
  rw [show  γ / 2 - γ / 8 + u *  -1   = γ / 2 - θ by rw [hθ]; ring] at a1 a7
  rw [show  Q γ + γ / 8 + u * 1  = Q γ + θ by rw [hθ]; ring] at a2 a4 a6
  rw [show  Q γ - γ / 8 + u *  -1   = Q γ - θ by rw [hθ]; ring] at a3 a5
  -- the inversion for `R`
  exact dualShift_of_product hγ hγirr hγ2 hθ₁ hθ₂ (dualShift_product hγ hγ2 hhR hμ hRm hX hM hBR hRv hSeed hShiftGluing hshift hRγ hθ₁ hθ₂ a1 a2 (bpz_analyticAt_complex_Gamma a7)) (by rwa [eq_of_eventuallyEq_nhdsNE_of_continuousAt
                                                                                              (hgerm _ (ofReal_mem_horizontalStrip hh'0 _)) a2.continuousAt a4.continuousAt, eq_of_eventuallyEq_nhdsNE_of_continuousAt
                                                                                                   (hgerm _ (ofReal_mem_horizontalStrip hh'0 _)) a3.continuousAt a5.continuousAt, show ((Q γ - θ : ℝ) : ℂ) = 2 * Q γ - ((Q γ + θ : ℝ) : ℂ) by push_cast; ring]) a7

omit hγ hγirr hγ2

/-- Reflection about a real point preserves globally codiscrete properties. -/
theorem codiscrete_reflect {p : ℂ → Prop} (hp : ∀ᶠ z in codiscrete ℂ, p z) :
    ∀ᶠ z in codiscrete ℂ, p (q - z) := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z => q - z
      invFun := fun z => q - z
      left_inv := fun z => sub_sub_cancel ..
      right_inv := fun z => sub_sub_cancel ..
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  apply eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr
  intro z
  exact (show Tendsto e _ _ by rw [Tendsto, e.map_punctured_nhds_eq]).eventually (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hp _)

/-- An inversion germ admits a global representative with prescribed physical values.
Outside the smaller strip both factors are one. The smaller strip also makes all
physical-value corrections globally codiscrete. -/
theorem exists_physical_inversion_representative {F : ℂ → ℂ} (v : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (hhH : h < H) (hF : MeromorphicOn F (horizontalStrip H)) (hinv : ∀ᶠ z in codiscreteWithin (horizontalStrip H),
      F z * F (q - z) = 1) (hphysical : ∀ᶠ z in codiscreteWithin (horizontalStrip H),
      z.im = 0 → lo < z.re → z.re < hi → F z = v z.re) :
    ∃ R , MeromorphicOn R (horizontalStrip h) ∧
      (∀ α , lo < α → α < hi → R α = v α) ∧
      ∀ᶠ z in codiscrete ℂ, R z * R (q - z) = 1 := by
  classical
  have hclosure : closure _ ⊆ horizontalStrip H := fun z hz => (closure_minimal
                                                                         (show horizontalStrip h ⊆ {z : ℂ | _ ≤ h} from
                                                                           fun z hz => (show _ < h from hz).le) (isClosed_le Complex.continuous_im.abs continuous_const) hz).trans_lt hhH
  let R₀ : ℂ → ℂ := fun z => if z ∈ horizontalStrip h then F z else 1
  let R : ℂ → ℂ := fun z =>
    if z.im = 0 ∧ lo < z.re ∧ z.re < hi then v z.re else R₀ z
  have hreal (z : ℂ) (hz : z.im = 0) : z ∈ horizontalStrip h := by
    simp_all [horizontalStrip]
  have heq : R₀ =ᶠ[codiscrete ℂ] R := by
    filter_upwards [ codiscreteWithin_restrict_closure
            (isOpen_horizontalStrip H) hclosure hphysical ] with z hz
    grind
  refine ⟨R, (show MeromorphicOn .. by
      apply (show MeromorphicOn .. from
        fun z hz => hF z (hz.trans hhH)).congr _ (isOpen_horizontalStrip h)
      intro z hz
      grind).congr_codiscreteWithin
    (heq.filter_mono ((codiscreteWithin_le_codiscrete_inf_principal _).trans inf_le_left))
    (isOpen_horizontalStrip h), ?_, ?_⟩
  · intro α hlo hhi
    simp [R, hlo, hhi]
  · filter_upwards [ codiscreteWithin_restrict_closure
            (isOpen_horizontalStrip H) hclosure hinv , heq, codiscrete_reflect q heq] with z hz he he'
    rw [← he, ← he']
    have href : q - z ∈ horizontalStrip h ↔ z ∈ horizontalStrip h := by
      simp [horizontalStrip]
    grind

/-- Applying the gluing equation of `DOZZ.structureConstant_reflected_shift_and_gluing` twice
cancels the three-point germ away from its discrete zeros. The resulting inversion identity is on
the entire strip. -/
theorem inversion_of_gluing {C : ℂ → ℂ} (hH : 0 < H) (hlohi : lo < hi) (hC : MeromorphicOn C (horizontalStrip H)) (hreal : ∀ y , lo < y → y < hi → C y ≠ 0) (hglue : ∀ᶠ z in codiscrete ℂ, C z = R z * C (q - z)) :
    ∀ᶠ z in codiscreteWithin (horizontalStrip H), R z * R (q - z) = 1 := by
  obtain ⟨x, hxlo, hxhi⟩ := exists_between hlohi
  have horder : meromorphicOrderAt C (x : ℂ) ≠ ⊤ := by
      have hx : _ ∧ _ := ⟨hxlo, hxhi⟩
      intro htop
      have hz := (tendsto_ofReal_nhdsNE x).eventually
        (meromorphicOrderAt_eq_top_iff.mp htop)
      have hI : ∀ᶠ y  in 𝓝[≠] x, y ∈ Ioo lo hi :=
        nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)
      obtain ⟨y, hyI, hyz⟩ := (hI.and hz).exists
      grind
  have hne := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hC
    fun z hz => hC.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_horizontalStrip  (by simp_all [horizontalStrip]) hz horder
  have hle := (codiscreteWithin_le_codiscrete_inf_principal (horizontalStrip H)).trans
    inf_le_left
  filter_upwards [hglue.filter_mono hle,
    (codiscrete_reflect q hglue).filter_mono hle, hne] with z hz hzr hzn
  grind

include hγ hγ2 hμ hX hM

/-- Positivity of the full physical three-point constant, including the moment
normalization, for a positive zero-mode exponent. -/
theorem structureConstant_pos {a b c : ℝ} (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ) (hs : 0 < sExp γ a b c) :
    0 < structureConstant P M γ μ a b c := by
  rw [residue_structureConstant_eq_unitVolume]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hμ _) (Real.Gamma_pos_of_pos hs))
    (by
      let _  := hX.1
      let Z : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![a, b] ![0, 1] c
      have hZm : AEMeasurable Z P :=
        gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _
      obtain ⟨t, ht, htT⟩ := exists_between (lt_min (by positivity)
                            (lt_min (mul_pos (by positivity) (sub_pos.mpr ha))
                              (lt_min (mul_pos (by positivity) (sub_pos.mpr hb))
                                (mul_pos (by positivity) (sub_pos.mpr hc)))) : 0 <  min (4 / γ ^ 2)
                                                                            (min (2 / γ * (Q γ - a)) (min (2 / γ * (Q γ - b)) (2 / γ * (Q γ - c)))) )
      have hz : Function.Injective (![0, 1] : Fin 2 → ℂ) := by
        simp
      obtain ⟨K, hK, hKb⟩ := coulombMass_moment_uniform_nonpos (N := 2) (Rr := 3) hX hγ hγ2 hM (by norm_num) (|a| + |b| + |c|) (neg_nonpos.mpr hs.le)
      have hnf : ∫⁻ ω, Z ω ^ (-sExp γ a b c) ∂P < ⊤ := by
        apply lt_of_le_of_lt (hKb _ ![a, b] c _ ?_ ?_ ?_
          le_rfl (neg_nonpos.mpr hs.le)) hK
        · intro j
          fin_cases j <;> norm_num
        · intro j
          fin_cases j
          · change |a| ≤ _
            grind
          · change |b| ≤ _
            grind
        grind
      have hne :  ∫⁻ ω, Z ω ^ (-sExp γ a b c) ∂P  ≠ 0 := by
        intro hzero
        obtain ⟨ω, hωp, hωz⟩ := ((show ∀ᵐ ω ∂P, 0 < Z ω ^ (-sExp γ a b c) by
            filter_upwards [ ae_pos_of_lintegral_rpow_neg_lt_top hZm hs hnf ,  ae_lt_top_of_lintegral_rpow_lt_top hZm ht (by
                apply coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM ![0, 1] hz ![a, b] c ht (htT.trans_le (min_le_left _ _))
                · simp_all
                grind) ] with ω hωp hωf
            positivity).and ((lintegral_eq_zero_iff' (hZm.pow_const _)).mp hzero)).exists
        exact hωp.ne' hωz
      unfold unitVolumeStructureConstant
      change 0 < 2 / γ * (∫⁻ ω, ENNReal.rpow .. ∂P).toReal
      rw [rho_moment_eq_coulomb_moment γ hX hγ hγ2 hM .., show (2 * Q γ - ( ∑ k : Fin 2, (![a, b] : Fin 2 → ℝ) k  + c)) / γ =
          -sExp γ a b c by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sExp]
          ring]
      exact mul_pos (by positivity) (ENNReal.toReal_pos hne hnf.ne))

include hγirr

/-- **The dual shift of `R` from the γ/2 crossing and the second dual seed**, with
`DOZZ.structureConstant_first_shift_strip` proved from the unreflected formula
(`structureConstant_first_shift_strip_unconditional`). -/
theorem reflectionR_dual_shift_unknown_constant_of_crossing_seed (hCross : ∀ μ α' ε α , 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) (hSeed : ∀ α ε α' , α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα , ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ R ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∃ cγ , cγ ≠ 0 ∧
                cγ =  γ ^ 2 / 4  * (μ * Real.pi) * R γ ∧
                ∀ᶠ z in codiscrete ℂ,
                  R z = -cγ * R (z + 2 / γ) /
                    (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
                      lFun (2 + 4 / γ ^ 2 - 2 * z / γ)) :=
  by
  have hShiftGluing := fun η hη α₂ α₃ hα₂ hα₃ =>
    structureConstant_reflected_shift_and_gluing_of_shifts (P := P) (X := X) (M := M) (γ := γ) (μ := μ) (η := η) (α₂ := α₂) (α₃ := α₃) hγ hγ2 hμ hη hX hM hα₂ hα₃ (reflectionR_first_shift_meromorphic_of_crossing (P := P) (X := X) (M := M) (γ := γ) (μ := μ) hγ hγ2 hμ hX hM hCross) ((fun η hη α₂ α₃ hα₂ => structureConstant_first_shift_strip_unconditional (P := P) (X := X) (M := M) (γ := γ) (μ := μ) (η := η) (α₂ := α₂) hγ hγ2 hμ hX hM hη α₃ hα₂) η hη α₂ α₃ hα₂ hα₃)
  obtain ⟨B, Z, hproj, hBd, h, hh, R, hRm, hRv, hshift⟩ := (reflectionR_first_shift_meromorphic_of_crossing (P := P) (X := X) (M := M) (γ := γ) (μ := μ) hγ hγ2 hμ hX hM hCross)
  obtain ⟨B₅, Z₅, -, hB₅, h₅, hh₅, R₅, hR₅m, hR₅v, hinv⟩ := (show ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ, IsSourceLateralProjection P X γ M Z ∧ (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧ ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ, MeromorphicOn R {z | |z.im| < h} ∧ (∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧ ∀ᶠ z in codiscrete ℂ, R z * R (2 * Q γ - z) = 1 by
      have hhalf : γ / 2 < 2 / γ := (lt_div_iff₀ hγ).mpr (by nlinarith)
      have hγQ : γ < Q γ := by unfold Q; linarith
      obtain ⟨η, hηpos, hηlt⟩ := exists_between
        (div_pos (sub_pos.mpr hγQ) (show (0 : ℝ) < 4 by norm_num))
      have hη : 0 < η ∧ Q γ - 2 * η > γ := ⟨hηpos, by linarith⟩
      let a  := Q γ - η / 2
      have ha : Q γ - η < a ∧ a < Q γ := by grind
      obtain ⟨B, Z, hSLP, hRD, H, hH, C, F, hC, hF, hCr, hFr, hglue, -⟩ :=
        hShiftGluing η hη a a ha ha
      obtain ⟨R, hRm, hRr, hRi⟩ := exists_physical_inversion_representative (F := F) (H := H) (h := H / 2) _ (γ / 2) _ (fun α => (reflectionR P γ μ α (B α) Z)) (half_pos hH) (half_lt_self hH) hF (inversion_of_gluing (C := C) (R := F) (H := H) (2 * Q γ) (2 * η) (Q γ) hH (by linarith [hη.2]) hC (by
                                                 intro y hylo hyhi
                                                 rw [hCr y hylo hyhi, Complex.ofReal_ne_zero]
                                                 apply (structureConstant_pos (P := P) (X := X) (γ := γ) (μ := μ) (a := y) (b := a) (c := a) M hγ hγ2 hX hμ hM hyhi ha.2 ha.2 ?_).ne'
                                                 apply div_pos _ hγ
                                                 linarith) (by simpa using hglue)) (by
          apply Eventually.of_forall
          intro z hzim hlo hhi
          rw [Complex.ext (Complex.ofReal_re _).symm (hzim.trans (Complex.ofReal_im _).symm)]
          exact hFr z.re hlo hhi)
      refine ⟨B, Z, hSLP, hRD, H / 2, half_pos hH, R, hRm, hRr, ?_⟩
      simp_all)
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  set cγ : ℂ := (γ : ℂ) ^ 2 / 4 * (μ * Real.pi : ℂ) * R γ with hcγ
  set D : ℂ → ℂ := fun z => lFun (-4 / (γ : ℂ) ^ 2) * lFun (2 * z / γ) *
    lFun (2 + 4 / (γ : ℂ) ^ 2 - 2 * z / γ) with hD
  set G : ℂ → ℂ := fun z => -cγ * R (z + ((2 / γ : ℝ) : ℂ)) / D z with hG
  have hGm : MeromorphicOn G (horizontalStrip h) := by
    intro z hz
    exact ((MeromorphicAt.const _ z).fun_mul (MeromorphicOn.comp_add_ofReal (h := h) hRm _ z hz)).fun_div (((meromorphicAt_lFun_comp analyticAt_const).fun_mul
                                                             (meromorphicAt_lFun_comp (f := fun w : ℂ => 2 * w / γ) (by fun_prop))).fun_mul
                                                             (meromorphicAt_lFun_comp (f := fun w : ℂ => 2 + 4 / (γ : ℂ) ^ 2 - 2 * w / γ)
                                                               (by fun_prop)))
  -- frequent agreement near `3γ/8`
  have hrel : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
      R (z + ((0 : ℝ) : ℂ)) = (fun z => -cγ / D z) z * R (z + ((2 / γ : ℝ) : ℂ)) := by
    intro w hw
    have hg := ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hRm hGm
      (isPreconnected_horizontalStrip (h := h)) (ofReal_mem_horizontalStrip hh _) hw (by
        refine (tendsto_affine_nhdsNE (z₀ := ((γ / 2 - γ / 8 : ℝ) : ℂ)) (a := -1) (by norm_num)).frequently (Eventually.frequently ?_)
        filter_upwards [ dualShift_eventually (P := P) (X := X) M hγ hγirr hγ2 hX hh hμ hM hRm hSeed hShiftGluing hBd hRv hshift (analyticAt_reflection_gamma (P := P) (X := X) M hγ hγirr hγ2 hh hμ hRm (fun I x => reflectionBarR_holomorphic_representation_of_crossing (P := P) (X := X) (M := M) (γ := γ) hγ hγ2 hX hM hCross I) hBd hRv) hh₅ hR₅m hB₅ hR₅v hinv ] with u hu
        rw [show ((γ / 2 - γ / 8 : ℝ) : ℂ) + (u : ℂ) *  -1  = ((γ / 2 - (γ / 8 + u) : ℝ) : ℂ) by
            push_cast
            ring, hu]
        simp only [hG, hD, hcγ]
        push_cast
        ring)
    filter_upwards [hg] with z hz
    rw [Complex.ofReal_zero, add_zero, hz]
    simp only [hG]
    ring
  have hRt : ∀ x : ℝ, cutoffStrip (h / 2) R _ = R x := fun x =>
    cutoffStrip_of_lt (by grind [Complex.ofReal_im])
  refine ⟨B, Z, hproj, hBd, h / 2, half_pos hh, cutoffStrip _ R,
    meromorphicOn_cutoffStrip hRm (half_le_self hh.le), fun α h1 h2 => by rw [hRt]; exact hRv α h1 h2,
    (γ : ℂ) ^ 2 / 4 * (μ * Real.pi : ℂ) * cutoffStrip (h / 2) R γ, ?_, rfl, ?_⟩
  · rw [hRt, hRv γ (by linarith) (by linarith)]
    refine mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hγ.ne')) (by norm_num)) ?_)
      (Complex.ofReal_ne_zero.mpr (by
        have hQ : Q γ = 2 / γ + γ / 2 := rfl
        have hγh : γ / 2 < 2 / γ := by
          gcongr
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hμ _).ne' ?_) (show 0 < reflectionExponent γ γ by apply div_pos <;> grind).ne')
          (reflectionBarR_positive_finite (P := P) (γ := γ) (α := γ) (B := B γ) (Z := Z) hγ hγ2 ⟨by linarith, by linarith⟩ (hBd γ (by linarith) (by linarith))).1.ne'
        exact Real.Gamma_ne_zero (reflectionExponent_gamma_ne hγ hγirr)))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ.ne')
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  · filter_upwards [ cutoff_relation_codiscrete (t₁ := 0) hh hrel ] with z hz
    rw [Complex.ofReal_zero, add_zero] at hz
    rw [hz, hRt]
    push_cast
    ring

omit hγirr hX hM

/-- **The endpoint conjunct of `reflection_endpoint_and_gamma_continuity`**: along any physical
witness family, `R̄ → 1` and `R → -1` as `α ↑ Q`. -/
theorem reflection_endpoint_limits {B : ℝ → Ω → BrownianPath × BrownianPath} (hData : ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) :
    Tendsto (fun α  => reflectionBarR P γ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 1) ∧
      Tendsto (fun α  => reflectionR P γ μ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 (-1)) :=
  ⟨by
      have hν₁ : 0 < Q γ - γ / 2 := by rw [show Q γ - γ / 2 = 2 / γ by unfold Q; ring]; positivity
      have hdata : ∀ ν : ℝ, 0 < ν → ν < Q γ - γ / 2 →
          _ := fun ν hν hν₁ =>
        hData (Q γ - ν) (by linarith) (by linarith)
      have hZ  := (hdata _ (half_pos hν₁) (half_lt_self hν₁)).2.1
      rw [show (fun α  => reflectionBarR ..) =
           fun α => (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
            (B (Q γ - (Q γ - α))) Z ω) (2 * (Q γ - α) / γ) ∂P).toReal  by
          simp [reflectionBarR, reflectionExponent]]
      exact (twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero hγ hν₁ hZ _ (fun ν hν hν₁' => by simpa using (hdata ν hν hν₁').1) (fun ν hν hν₁' => (hdata ν hν hν₁').2.2) (lateralGMC_ne_zero_ae hZ) (by
    simpa using ((show Continuous  fun ν  => 2 * ν / γ  by fun_prop).tendsto 0).mono_left  nhdsWithin_le_nhds ) fun ν hν => (div_pos (by positivity) hγ).le).comp (by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, ?_⟩
          · simpa using (show ContinuousAt (fun α  => Q γ - α) (Q γ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with α hα
            grind), by
      have hQ : γ / 2 < Q γ := by
        unfold Q
        simp_all
      have hν₁ : 0 < Q γ - γ / 2 := by positivity
      have hdata : ∀ ν : ℝ, 0 < ν → ν < Q γ - γ / 2 →
          IsReflectionData .. := fun ν hν hν₁ =>
        hData (Q γ - ν) (by linarith) (by linarith)
      exact reflectionR_tendsto_Q_of_zeroDriftMoment γ hγ hμ (twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero hγ hν₁ (hdata _ (half_pos hν₁) (half_lt_self hν₁)).2.1 _ (fun ν hν hν₁' => by simpa using (hdata ν hν hν₁').1) (fun ν hν hν₁' => (hdata ν hν hν₁').2.2) (lateralGMC_ne_zero_ae (hData ((γ / 2 + Q γ) / 2) (by linarith) (by linarith)).2.1) (by
                                                          simpa using ((show Continuous  fun ν  => 2 * ν / γ  by fun_prop).tendsto 0).mono_left  nhdsWithin_le_nhds ) fun ν hν => (div_pos (by positivity) hγ).le)⟩

omit hγ hγ2 in
include hX in
/-- **Endpoint limits and continuity in `γ` from the `R̄` representation.** -/
theorem reflection_endpoint_and_gamma_continuity_of_representation {M : ℝ → Ω → Measure ℂ} (hM : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ)) (hBarRRepresentation : ∀ (γ : ℝ) (Mγ : Ω → Measure ℂ) (_ : 0 < γ) (_ : γ < 2) (_ : IsGMCOf P X γ Mγ)
      (I : Set ℝ) (_ : IsCompact I) (_ : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ Mγ Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V , IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f , DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f α = (unitVolumeStructureConstant P Mγ γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
              ∀ α ∈ I, rbarCoefficient γ α * f α =
                (reflectionBarR P γ α (B α) Z)) :
    ∃ B : ℝ → ℝ → Ω →
        BrownianPath × BrownianPath,
      ∃ Z : ℝ → Ω → Measure ℝ,
        (∀ γ, 0 < γ → γ < 2 →
          IsSourceLateralProjection P X γ (M γ) (Z γ) ∧
            ∀ α, γ / 2 < α → α < Q γ →
              IsReflectionData P γ α (B γ α) (Z γ)) ∧
          (∀ γ, 0 < γ → γ < 2 →
            Tendsto (fun α  =>
              reflectionBarR P γ α (B γ α) (Z γ))
              (𝓝[<] (Q γ)) (𝓝 1) ∧
            Tendsto (fun α  =>
              reflectionR P γ μ α (B γ α) (Z γ))
              (𝓝[<] (Q γ)) (𝓝 (-1))) ∧
          (∀ K : Set (ℝ × ℝ), IsCompact K →
            (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) →
              ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K ∧
                ((∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
                  ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K)) ∧
          ∀ K : Set (ℝ × (Fin 3 → ℝ)), IsCompact K →
            (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧
              ExtendedSeiberg3 q.1 (q.2 0) (q.2 1) (q.2 2)) →
              ContinuousOn (fun q => unitVolumeStructureConstant P (M q.1) q.1
                (q.2 0) (q.2 1) (q.2 2)) K := by
  have hW (γ : ℝ) : ∃ BZ : (ℝ → Ω → BrownianPath × BrownianPath) × (Ω → Measure ℝ),
      0 < γ → γ < 2 → IsSourceLateralProjection P X γ (M γ) BZ.2 ∧
        ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BZ.1 α) BZ.2 := by
    by_cases h : 0 < γ ∧ γ < 2
    · obtain ⟨A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, hLat⟩ :=
        equatorGFF_lateral_GMC_decomposition hX h.1 h.2 (hM γ h.1 h.2)
      have hSLP : IsSourceLateralProjection P X γ _
          _ :=
        ⟨hX, hM γ h.1 h.2, A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL,
          Eventually.of_forall fun _ => rfl⟩
      obtain ⟨B, hB⟩ := exists_reflectionData_family hSLP hLat
      exact ⟨(B, fun ω => lateralProjectedGMC γ _ _),
        fun _ _ => ⟨hSLP, fun α _ hα => hB α hα⟩⟩
    simp_all
  choose BZ hBZ using hW
  have hData : ∀ γ, _ :=
    fun γ h1 h2 α => (hBZ γ h1 h2).2 α
  refine ⟨fun γ => (BZ γ).1, fun γ => (BZ γ).2, fun γ => hBZ γ,
    fun γ h1 h2 => reflection_endpoint_limits h1 h2 hμ _ (hData γ h1 h2),
    fun K hK => (by
      intro hKdom
      set ι : ℝ × ℝ → ℝ × (Fin 3 → ℝ) := fun q => (q.1, ![q.2, q.1, q.2]) with hι
      have hιc : Continuous ι := by
        fun_prop
      have hR : ContinuousOn (fun q => reflectionBarR P q.1 q.2 ((fun γ => (BZ γ).1) q.1 q.2) ((fun γ => (BZ γ).2) q.1)) K := by
        have hcont  :=
          Complex.continuous_re.comp_continuousOn ((continuousOn_rbarCoefficient.mono hKdom).mul
            (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_unitVolumeStructureConstant hX hM (hK.image hιc) (by
                                                     rintro _ ⟨q, hq, rfl⟩
                                                     obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
                                                     exact ⟨hγ, hγ2, extendedSeiberg3_diag_gamma hγ hγ2 hα1 hα2⟩)).comp hιc.continuousOn (mapsTo_image ..))))
        refine hcont.congr fun q hq => ?_
        obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
        show reflectionBarR .. = (rbarCoefficient .. * (unitVolumeStructureConstant P (M (q.1)) (q.1) (q.2) (q.1) (q.2))).re
        obtain ⟨hγ, hγ2, hα1, hα2⟩ := (hKdom q hq)
        obtain ⟨B', Z', -, hRD', V, -, -, f, -, hf, -, hcoef⟩ := hBarRRepresentation _ _ hγ hγ2 (hM _ hγ hγ2)
          {(q.2)} isCompact_singleton (by
            grind)
        grind [Complex.ofReal_re, reflectionBarR_eq_of_isReflectionData]
      refine ⟨hR, fun hpole => ?_⟩
      have hp : ContinuousOn (fun q : ℝ × ℝ => reflectionExponent q.1 q.2) K := by
        unfold reflectionExponent Q
        have hγne : ∀ q _, _ := fun q hq => (hKdom q hq).1.ne'
        fun_prop
      have hΓc : ContinuousOn Real.Gamma {x  | _} := fun x hx =>
        (Real.differentiableAt_Gamma hx).continuousAt.continuousWithinAt
      have hnp : ∀ q ∈ K, ∀ m : ℕ, -reflectionExponent q.1 q.2 ≠ -m := by
        intro q hq m hm
        obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
        have hp0 : 0 < reflectionExponent q.1 q.2 := by
          unfold reflectionExponent
          positivity
        have hm' : reflectionExponent q.1 q.2 = m := by linarith
        rcases m with _ | n
        · grind
        · apply hpole <;> assumption
      have hΓ  :=
        hΓc.comp hp.neg hnp
      have hμp  :=
        continuousOn_const.rpow hp fun _ _ => Or.inl hμ.ne'
      unfold reflectionR
      fun_prop),
    fun K => continuousOn_unitVolumeStructureConstant hX hM⟩

/-- **`R = R^DOZZ` off the poles, from the second dual seed.** `hseedTwo` is the complete statement
of `dual_crossing_seed_two` at universe `0`. -/
theorem reflection_Rtheor_off_poles_of_seedTwo (hseedTwo : ∀ {Ω : Type} [MeasurableSpace Ω]
    P M X
    γ μ α ε α'
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε Bα ,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        IsReflectionData P γ α Bα Z ∧
        reflectionR P γ μ ε Bε Z *
            structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
          dualCrossingL γ ε α α' *
            reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') {α : ℝ} (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) (B : Ω → BrownianPath × BrownianPath) (hData : IsReflectionData P γ α B Z) :
     reflectionR P γ μ α B Z  = reflectionDOZZ γ μ α :=
  by
  obtain ⟨-, Ω₀, _, P₀, X₀, -, hX₀, -⟩ := dozz_existence one_pos one_lt_two
  have hMex (g : ℝ) : ∃ M , 0 < g → g < 2 → IsGMCOf P₀ X₀ g M := by
    by_cases hg : 0 < g ∧ g < 2
    · obtain ⟨-, M, -, hM⟩ := equatorGFF_circle_average_GMC_exists P₀ X₀ hX₀ g hg.1 hg.2
      grind
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose M₀ hM₀ using hMex
  -- endpoint and continuity data (`hCont`) along one witness family
  obtain ⟨B₀, Z₀, hData₀, hEnd₀, hCont₀, -⟩ := (fun {Ω} [MeasurableSpace Ω] P X M hX μ hμ hM => reflection_endpoint_and_gamma_continuity_of_representation hX hμ hM fun γ Mγ hγ hγ2 hMγ I x => reflectionBarR_holomorphic_representation_of_crossing hγ hγ2 hX hMγ (fun μ' α' ε α hμ' h1 h2 h3 h4 h5 => (gammaHalf_crossing hγ hX hμ' hMγ hγ2 h1 h2 h3 h4 h5).right) I) P₀ X₀ M₀ hX₀ μ hμ hM₀
  rw [reflectionR_eq_of_isReflectionData ((hData₀ γ hγ hγ2).2 α hα.1 hα.2) μ hData]
  -- continuity in the coupling reduces to irrational `γ²`
  refine reflectionR_eq_reflectionDOZZ_of_irrational_of_continuousOn hγ hμ hγ2 ?_ (fun K hK hKphys => (hCont₀ K hK hKphys).2) hα hPole
  intro g hg hg2 hirr a ha1 ha2 hPole'
  have hD₀  :=
    (hData₀ g hg hg2).2
  -- the two shift laws (`hFirst`, `hDual`) for interpolants along their own witnesses
  obtain ⟨B₁, Z₁, -, hD₁, h₁, hh₁, R₁, hR₁, hR₁α, hshift₁⟩ :=
    (fun P X M γ μ hγ hγ2 hμ hX hM => reflectionR_first_shift_meromorphic_of_crossing hγ hγ2 hμ hX hM fun μ' α' ε α hμ' h1 h2 h3 h4 h5 => (gammaHalf_crossing hγ hX hμ' hM hγ2 h1 h2 h3 h4 h5).2) P₀ X₀ (M₀ g) g μ hg hg2 hμ hX₀ (hM₀ g hg hg2)
  obtain ⟨B₂, Z₂, -, hD₂, h₂, hh₂, R₂, hR₂, hR₂α, c, -, -, hshift₂⟩ :=
    (fun P X M γ μ hγ hγ2 hγirr hμ hX hM => reflectionR_dual_shift_unknown_constant_of_crossing_seed M hγ hγirr hγ2 hX hμ hM (fun μ' α' ε α hμ' h1 h2 h3 h4 h5 => (gammaHalf_crossing hγ hX hμ' hM hγ2 h1 h2 h3 h4 h5).2) fun α ε α' h1 h2 h3 h4 => hseedTwo P M X γ μ α ε α' hγ hγ2 hμ h1 h2 h3 h4 hX hM) P₀ X₀ _ g μ hg hg2 hirr hμ hX₀ (hM₀ g hg hg2)
  -- witness independence moves both interpolants onto the reference family
  exact reflectionR_eq_reflectionDOZZ_of_shifts hg hg2 hμ ⟨ha1, ha2⟩ hPole' hirr hD₀ hh₁ hh₂ hR₁ hR₂ (fun b h1 h2 => by
rw [hR₁α b h1 h2, reflectionR_eq_of_isReflectionData (hD₀ b h1 h2) μ (hD₁ b h1 h2)]) (fun b h1 h2 => by
rw [hR₂α b h1 h2, reflectionR_eq_of_isReflectionData (hD₀ b h1 h2) μ (hD₂ b h1 h2)]) hshift₁ hshift₂ (by
      intro a ha
      obtain ⟨m, hm, hm1, hm2⟩ : ∃ m , 0 < m ∧ m ≤ a - g / 2 ∧ m ≤ Q g - a :=
        ⟨min _ _, lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2), min_le_left _ _,
          min_le_right _ _⟩
      have hsub : Icc (a - m / 2) (a + m / 2) ⊆ Ioo (g / 2) (Q g) := fun b hb =>
        ⟨by grind, by grind⟩
      have hKphys : ∀ q ∈  {g}  ×ˢ Icc (a - m / 2) (a + m / 2),
          0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1 := by
        grind
      exact ((((fun K hK hKphys => (hCont₀ K hK hKphys).1) _ (isCompact_singleton.prod isCompact_Icc) hKphys).comp (Continuous.prodMk_right g).continuousOn fun b hb => ⟨rfl, hb⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt) (hEnd₀ g hg hg2).2

end DOZZ.Proofs
