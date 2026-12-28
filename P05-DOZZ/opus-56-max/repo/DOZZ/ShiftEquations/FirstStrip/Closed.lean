module

public import DOZZ.ShiftEquations.Reflection.RbarContinuity
public import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
public import DOZZ.Correlations.Residue.Assembly
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Correlations.SumTail.Reduction
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.ShiftEquations.DualR.Limits
import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.ShiftEquations.Shift.RbarShift
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.TwoPole.Expansion
public import DOZZ.Statements.FourPoint.GammaHalfMoment
import Mathlib.Analysis.Meromorphic.Complex
public import DOZZ.Complex.Basic
public import DOZZ.Correlations.Tails.OneInsertionTail
public import DOZZ.ShiftEquations.Shift.Continuation3
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.Statements.FourPoint.FourPointT
import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.FourPoint.Diagonal.Assembly
import DOZZ.Hypergeom.GaussConnectionMinus
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.ShiftEquations.DualR.Segment
import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.FourPoint.BPZ.GammaHalfFullUnreflectedFormula
import DOZZ.DOZZAlgebra.FormulaShiftB
import DOZZ.Upsilon.ZeroStructure
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.DiscreteSubset
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.ShiftEquations.Gluing.BandLine

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ}
  {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)

include hγ hγ2 hX hM

/-- **The `R̄` representation from the γ/2 crossing alone** (the residue bridge is the theorem
`unitVolumeStructureConstant_threeToTwo_residue_bridge`). -/
theorem reflectionBarR_holomorphic_representation_of_crossing (hCross : ∀ μ α' ε α , 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) (I : Set ℝ) (hI : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α ∈ I,
            IsReflectionData P γ α (B α) Z) ∧
            ∃ V , IsOpen V ∧
              (∀ α ∈ I, (α : ℂ) ∈ V) ∧
              ∃ f , DifferentiableOn ℂ f V ∧
                (∀ α ∈ I,
                  f α =
                    (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
                DifferentiableOn ℂ
                  (fun z => rbarCoefficient γ z * f z) V ∧
                 ∀ α ∈ I,
                  rbarCoefficient γ α * f α =
                     reflectionBarR P γ α (B α) Z   :=
  reflectionBarR_holomorphic_representation_of_deps hγ hγ2 hX hM hCross (fun α2 α3 => unitVolumeStructureConstant_threeToTwo_residue_bridge γ α2 α3 hγ hγ2 hX hM) (unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM) I hI

include hμ

/-- **The first shift of `R` from the γ/2 crossing alone** (the residue bridge and the tail estimate
are the theorems `unitVolumeStructureConstant_threeToTwo_residue_bridge` and
`twoInsertion_tail_sum_uniform`). -/
theorem reflectionR_first_shift_meromorphic_of_crossing (hCross : ∀ μ α' ε α , 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R α =
                   reflectionR P γ μ α (B α) Z ) ∧
              ∀ᶠ z in codiscrete ℂ,
                R (z - γ / 2) =
                  -(μ * Real.pi) * R z /
                    (lFun (- γ ^ 2  / 4) *
                      lFun (γ * z / 2 - γ ^ 2 / 4) *
                      lFun (2 + γ ^ 2 / 2 - γ * z / 2)) :=
  by
  have hBridge := (fun α2 α3 => unitVolumeStructureConstant_threeToTwo_residue_bridge γ α2 α3 hγ hγ2 hX hM)
  have hHolo := (unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM)
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ := id hHolo
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  -- the holomorphic `R̄`-representation on the whole reflection interval
  obtain ⟨B, Z, hSLP, hRD, V, hV, hVI, f, -, -, hcf, hcoef⟩ :=
    reflectionBarR_holomorphic_representation_of_deps hγ hγ2 hX hM hCross hBridge hHolo (Ioo (γ / 2) (Q γ)) fun α hα => hα
  set g : ℂ → ℂ := fun z => rbarCoefficient γ z * f z with hg
  -- the unit-volume shift near `Q`
  obtain ⟨η₀, hη₀, hwin⟩ := exists_twoPoleWindow hγ hγ2
  set η₁ := min η₀ (2 / γ - γ / 2) with hη₁
  have hη₁pos : 0 < η₁ := lt_min hη₀ (by linarith)
  have hη₁le : η₁ ≤ 2 / γ - γ / 2 := min_le_right _ _
  have hrel : ∀ x : ℝ, Q γ - η₁ < x → x < Q γ →
      g (x - (γ / 2 : ℝ)) = rbarShiftMultiplier γ x * g x := by
    intro x hx1 hx2
    obtain ⟨δ, hW⟩ := hwin (Q γ - x) (by linarith)
      (by grind [min_le_left])
    have hshift := reflectionBarR_shift_of_window hγ hγ2 hX hM hCross hBridge (fun K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3 F2s F3s radius supBound derivBound lowerBound hF2 => (by
        intro hF3
        exact sumtail_twoInsertion_tail_sum_uniform_of_oneInsertion_tail hγ2 hγ hX hM hK2 hK3 hpos2 hpos3 hsep hA2 hA3 hα2 hα3 hF2 hF3 (oneInsertion_tail_uniform P X M γ hγ hγ2 hX hM))) hV₃ hV₃mem hf₃ hf₃eq hW (B (x - γ / 2)) Z (by rw [sub_sub_cancel]; exact hRD _ ⟨by linarith, by linarith⟩) (B x) Z (by grind)
    rw [sub_sub_cancel] at hshift
    simp only [hg]
    rw [← Complex.ofReal_sub, hcoef (x - γ / 2) ⟨by linarith, by linarith⟩,
      hcoef x ⟨by linarith, hx2⟩, rbarShiftMultiplier_ofReal, hshift]
    simp
  -- continuation by the shift equation
  obtain ⟨h, hh, G, hGm, hGg, hGrel⟩ := exists_meromorphicOn_strip_of_shift  (by linarith) (by positivity) (by linarith) le_rfl hV hcf (by
      intro x _
      exact (show AnalyticAt ℂ _ x by fun_prop).meromorphicAt.div (((MeromorphicAt.const _ _).mul (meromorphicAt_lFun_comp 
                                   (by fun_prop))).mul (meromorphicAt_lFun_comp 
                                          (z := x) (by fun_prop)))) (by rw [hQ]; linarith) (fun x h1 h2 => hVI x ⟨h1, h2⟩) (rbarShiftMultiplier_analyticAt_ne_zero hγ hγ2) hrel
  -- the full coefficient, cut off outside a thinner strip
  set R : ℂ → ℂ := reflectionRFromBar γ μ G with hR
  set Rf : ℂ → ℂ := fun z => if |z.im| < h / 2 then R z else 0 with hRf
  have hRfin (z : ℂ) : |z.im| < h / 2 → Rf z = R z := fun hz => by simp [hRf, hz]
  have hRfout (z : ℂ) : ¬ |z.im| < h / 2 → Rf z = 0 := fun hz => by simp [hRf, hz]
  refine ⟨B, Z, hSLP, fun α h1 h2 => hRD α ⟨h1, h2⟩, h / 2, half_pos hh, Rf, ?_, ?_, ?_⟩
  · -- meromorphy on the thinner strip
    intro z hz
    have hz' : |z.im| < h / 2 := hz
    have hzh : z ∈ horizontalStrip h := by
      change |z.im| < h
      linarith
    refine (meromorphicOn_reflectionRFromBar (γ := γ) hμ hGm z hzh).congr ?_
    have hopen : IsOpen {w : ℂ | |w.im| < h / 2} := isOpen_horizontalStrip (h / 2)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz')] with w hw
    exact (hRfin w hw).symm
  · -- values on the reflection interval
    intro α h1 h2
    rw [hRfin α (by grind [Complex.ofReal_im])]
    exact reflectionRFromBar_ofReal hμ ((hGg α h1 h2).trans (hcoef α ⟨h1, h2⟩))
  · -- the first shift along the codiscrete filter
    rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
    intro x
    have hzero : ∀ w : ℂ, ¬ |w.im| < h / 2 →
        Rf (w - γ / 2) = -(μ * Real.pi) * Rf w /
          (lFun (-(γ ^ 2) / 4) * lFun (γ * w / 2 - γ ^ 2 / 4) *
            lFun (2 + γ ^ 2 / 2 - (γ : ℂ) * w / 2)) := fun w hw => by
      have hw' : ¬ |(w - γ / 2).im| < h / 2 := by
        simpa [Complex.sub_im] using hw
      simp [hRfout w hw, hRfout _ hw']
    by_cases hx : |x.im| < h
    · filter_upwards [hGrel x hx, eventually_ne_nhdsNE_any (x := x) (Q γ + γ / 2)] with w hw1 hw2
      by_cases hw : |w.im| < h / 2
      · have hw' : |(w - γ / 2).im| < h / 2 := by simpa [Complex.sub_im] using hw
        rw [hRfin w hw, hRfin _ hw']
        refine reflectionRFromBar_shift hμ hγ hw1 ?_
        intro hp
        apply hw2
        unfold reflectionExponentC at hp
        have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
        field_simp at hp
        linear_combination (-1 / 2 : ℂ) * hp
      · exact hzero w hw
    · have hopen : IsOpen {w : ℂ | h / 2 < |w.im|} :=
        isOpen_lt continuous_const Complex.continuous_im.abs
      have hxo : h / 2 < |x.im| := by
        linarith
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hxo)] with w hw
      apply hzero <;> grind

omit hγ hγ2 hX hM hμ in
/-- **The first structure shift at real points**, from the unreflected formula. -/
theorem firstShift_real_of_unreflected {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hUnreflectedFormula : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
              ‖gaussFMinus H a b c z‖ ^ 2 +
             -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
              structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
                ‖gaussFPlus H a b c z‖ ^ 2)
    (h1 : γ / 2 < α₁) (h2 : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
     structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃  =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α₁ α₂ α₃ *
         structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃  := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hc := bpz_gaussParameterC_half_mem _ hγ _ h1 h2
  have hK :  -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  * structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ = gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) * structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ := by
      obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
      have hα₁Q : α₁ < Q γ := by linarith
      have hc := bpz_gaussParameterC_half_mem _ hγ _ h1 h2
      have h22 := degenerateFourPoint_diagonal_classification hH hγ hγ2 hμ (Or.inl rfl) hα₁Q hα₂ hα₃ hs hX hM
      have h36 : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
              ‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
                (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
              -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
              structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃  *
              ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
                (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 := by
        grind
      exact second_coefficient_of_classification hH (seeds_ne_int_of_mem_Ioo hc.1 hc.2) h22 h36
  -- the three `l`-factors are real, finite and nonzero
  set x₁ : ℝ := γ * α₁ / 2 with hx₁
  have hx₁0 : γ ^ 2 / 4 < x₁ := by
    rw [hx₁]
    nlinarith
  have hx₁1 : x₁ < 1 := by
    rw [hx₁]
    have  := mul_lt_mul_of_pos_left h2 hγ
    grind
  have hγsq : 0 < γ ^ 2 / 4 := by positivity
  have hγsq1 : γ ^ 2 / 4 < 1 := by nlinarith
  have hl₁ : lFun x₁ ≠ 0 := lFun_ne_zero
    (ofReal_ne_neg_nat_of_mem (Or.inr (Or.inl ⟨by linarith, hx₁1⟩)))
    (by
      rw [show (1 : ℂ) - x₁ = (1 - x₁ : ℝ) by simp]
      apply ofReal_ne_neg_nat_of_mem <;> grind)
  have hl₂ : lFun (-(γ ^ 2 / 4) : ℝ) ≠ 0 := lFun_ne_zero
    (ofReal_ne_neg_nat_of_mem (Or.inl ⟨by linarith, by linarith⟩))
    (by
      rw [show (1 : ℂ) - (-(γ ^ 2 / 4) : ℝ) = (1 + γ ^ 2 / 4 : ℝ) by simp]
      apply ofReal_ne_neg_nat_of_mem <;> grind)
  have hl₃ : lFun ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) ≠ 0 := lFun_ne_zero
    (ofReal_ne_neg_nat_of_mem (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))
    (by
      rw [show (1 : ℂ) - ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) = ( -(1 + γ ^ 2 / 4 - x₁)  : ℝ) by
        push_cast; ring]
      apply ofReal_ne_neg_nat_of_mem <;> grind)
  -- the planar Gauss constant in terms of the three factors
  have hG :  planarGaussConstant (γ ^ 2 / 2) (γ * α₁)  =
      Real.pi / (lFun x₁ * lFun (-(γ ^ 2 / 4) : ℝ) *
        lFun ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ)) := by
    unfold planarGaussConstant
    grind
  have hA := gaussCoefficientRatio_mul_eq_shiftCoeffA_half (α₂ := α₂) (α₃ := α₃) hγ
    (z := α₁) (ne_of_lt hc.2)
  rw [show lFun _ * lFun _ *
      lFun _ =
      lFun x₁ * lFun (-(γ ^ 2 / 4) : ℝ) * lFun (2 + γ ^ 2 / 4 - x₁ : ℝ) by
      have e1 : -(γ / 2 : ℝ) ^ 2 = ((-(γ ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
      have e2 : ((γ / 2 : ℝ) : ℂ) * α₁ = (x₁ : ℂ) := by rw [hx₁]; push_cast; ring
      have e3 : (2 : ℂ) + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁ =
          ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) := by simp_all
      grind] at hA
  -- assemble
  have hKc := congrArg (fun r : ℝ => (r : ℂ)) hK
  simp only [Complex.ofReal_mul, Complex.ofReal_neg] at hKc
  rw [show ((planarGaussConstant ..).re : ℂ) =
      planarGaussConstant .. by
      rw [hG, lFun_real_argument, lFun_real_argument, lFun_real_argument]
      norm_cast, hG] at hKc
  have hμc  := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [show shiftCoeffA .. =
    shiftCoeffA γ ((γ / 2 : ℝ) : ℂ) α₁ α₂ α₃ by simp, ← hA]
  grind

/-- **The first structure shift on a strip with no remaining input** (the exact statement of
`DOZZ.structureConstant_first_shift_strip`). -/
theorem structureConstant_first_shift_strip_unconditional {η : ℝ} (hη : 0 < η ∧ Q γ - 2 * η > γ) {α₂ : ℝ} (α₃ : ℝ) (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ) (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) :
    ∃ h , 0 < h ∧ ∃ C : ℂ → ℂ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α , 2 * η < α → α < Q γ →
        C α =  structureConstant P M γ μ α α₂ α₃ ) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
            C (z - γ / 2) :=
  by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  obtain ⟨hη0, hηQ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγc  := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hμc  := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hπc  := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  -- the continued slice and its window of holomorphy
  set ℓ : ℂ → Fin 3 → ℂ := tripleFirst (α₂ : ℂ) (α₃ : ℂ) with hℓ
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (ℓ z) with hg
  set W : Set ℂ := ℓ ⁻¹' V₃ ∩ {z | 0 < (sExpC γ (ℓ z)).re} with hW
  have hsc : Continuous fun z => sExpC γ (ℓ z) := by
    unfold sExpC
    exact ((((differentiable_pi.mp (differentiable_tripleFirst) 0).continuous.add
      (differentiable_pi.mp (differentiable_tripleFirst) 1).continuous).add
      (differentiable_pi.mp (differentiable_tripleFirst) 2).continuous).sub
      continuous_const).div_const _
  have hWo : IsOpen W := (hV₃.preimage (differentiable_tripleFirst).continuous).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hsc))
  have hgd : DifferentiableOn ℂ g W := fun z hz =>
    (analyticAt_structureConstantH_comp' _ hV₃ hf₃ hμ (differentiable_tripleFirst) hz.1 (bpz_analyticAt_complex_Gamma fun n hn => by
        have h : 0 < (sExpC γ (ℓ z)).re := hz.2
        rw [hn] at h
        simp at h
        grind)).differentiableAt.differentiableWithinAt
  have hES : ∀ x : ℝ, 2 * η < x → x < Q γ → ExtendedSeiberg3 γ x α₂ α₃ := fun x h1 h2 =>
    extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηQ⟩ hα₂ hα₃ (by
      grind) h2
  have hWab : ∀ x : ℝ, 2 * η < x → x < Q γ → (x : ℂ) ∈ W := fun x h1 h2 => by
    refine ⟨?_, ?_⟩
    · show ℓ x ∈ V₃
      rw [hℓ, tripleFirst_ofReal]
      tauto
    · show 0 < (sExpC γ (ℓ x)).re
      rw [hℓ, tripleFirst_ofReal, sExpC_complexify, Complex.ofReal_re]
      unfold sExp
      exact div_pos (by simp; linarith) hγ
  have hgv : ∀ x : ℝ, 2 * η < x → x < Q γ → g x = (structureConstant P M γ μ x α₂ α₃ : ℂ) :=
    fun x h1 h2 => by
      simp only [hg, hℓ]
      rw [tripleFirst_ofReal]
      exact structureConstantH_complexify hμ (hf₃eq ![x, α₂, α₃] (hES x h1 h2))
  -- the shift coefficient and the multiplier
  set A : ℂ → ℂ := fun z => shiftCoeffA γ (γ / 2) z (α₂ : ℂ) (α₃ : ℂ) with hA
  have hAm : MeromorphicOn A univ := by
      intro z _
      have hc : ∀ w : _, AnalyticAt ℂ w z → MeromorphicAt _ z :=
        fun w => meromorphicAt_lFun_comp
      refine  ((((hc _ analyticAt_const).fun_mul (hc _ (by fun_prop))).fun_mul
        (hc _ (by fun_prop))).fun_mul (hc _ (by fun_prop))).fun_div
        (((hc _ (by fun_prop)).fun_mul (hc _ (by fun_prop))).fun_mul (hc _ (by fun_prop)))
  have hAne : ∀ᶠ z in codiscrete ℂ, A z ≠ 0 :=
    eventually_shiftCoeffA_ne_zero (γ := γ) (div_ne_zero hγc two_ne_zero) (lFun_ne_zero (fun n => by
        have h := ofReal_ne_neg_nat_of_mem (r := -(γ / 2) ^ 2) (Or.inl
          ⟨by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le], by
          linarith only [sq_pos_of_pos hγ]⟩) n
        simp_all) fun n => by
       have h := ofReal_ne_neg_nat_of_mem (r := 1 + (γ / 2) ^ 2)
         (Or.inr (Or.inr ⟨by linarith only [sq_pos_of_pos hγ],
           by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]⟩)) n
       simp_all)
  -- a window where `𝒜(· - γ/2)` is analytic and nonzero
  set x₀ : ℝ := (γ + 2 * η + Q γ) / 2 with hx₀
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ : ∃ u : ℝ, (AnalyticAt ℂ A (((x₀ + u : ℝ) : ℂ) - γ / 2) ∧
      A (((x₀ + u : ℝ) : ℂ) - γ / 2) ≠ 0) ∧ u ∈ Ioo (-((Q γ - γ - 2 * η) / 4))
        ((Q γ - γ - 2 * η) / 4) := by
    have e1 := eventually_ofReal_affine (x₀ := x₀ - γ / 2) (s := 1) one_ne_zero
      (hAm (((x₀ - γ / 2 : ℝ) : ℂ)) (mem_univ _)).eventually_analyticAt
    have e2 := eventually_ofReal_affine (p := fun z => A z ≠ 0) (x₀ := x₀ - γ / 2) (s := 1)
      one_ne_zero ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hAne) _)
    have hI : Ioo (-((Q γ - γ - 2 * η) / 4)) ((Q γ - γ - 2 * η) / 4) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (nhdsWithin_le_nhds hI)).exists
    have e : (((x₀ - γ / 2 + u * 1 : ℝ) : ℂ)) = ((x₀ + u : ℝ) : ℂ) - γ / 2 := by
      push_cast; ring
    grind
  set x₁ : ℝ := x₀ + u with hx₁
  have hx₁a : γ + 2 * η < x₁ := by rw [hx₁, hx₀]; linarith [hu3.1]
  have hx₁b : x₁ < Q γ := by rw [hx₁, hx₀]; linarith [hu3.2]
  have hloc : ∀ᶠ x : ℝ in 𝓝 x₁, AnalyticAt ℂ A (x - γ / 2) ∧ A (x - γ / 2) ≠ 0 := by
    have hc : ContinuousAt (fun x : ℝ => (x : ℂ) - γ / 2) x₁ := by fun_prop
    have h1 := eventually_analyticAt_comp (φ := fun x : ℝ => (x : ℂ) - γ / 2) hc hu1
    have h2 : ∀ᶠ x : ℝ in 𝓝 x₁, A ((x : ℂ) - γ / 2) ≠ 0 :=
      (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) - γ / 2) (x := x₁) hu1.continuousAt
        hc).eventually_ne hu2
    exact h1.and h2
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hloc
  set d₁ : ℝ := max (x₁ - δ / 2) (γ + 2 * η) with hd₁
  set d₂ : ℝ := min (x₁ + δ / 2) (Q γ) with hd₂
  have hd₁₂ : d₁ < d₂ := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by linarith))
  have hd₁a : 2 * η + γ ≤ d₁ := by grind [le_max_right]
  have hd₂b : d₂ ≤ Q γ := min_le_right _ _
  -- the multiplier and the real relation
  set m : ℂ → ℂ := fun z => -(Real.pi * μ) * (A (z - γ / 2))⁻¹ with hm
  have hmm : MeromorphicOn m univ := fun z _ =>
    (MeromorphicAt.const _ z).fun_mul ((hAm (z - γ / 2) (mem_univ _)).comp_analyticAt
      (g := fun w : ℂ => w - γ / 2) (by fun_prop)).inv
  have hm0 : ∃ z₀ : ℂ, AnalyticAt ℂ m z₀ ∧ m z₀ ≠ 0 := by
    refine ⟨x₁, ?_, ?_⟩
    · have ha : AnalyticAt ℂ (fun z : ℂ => A (z - γ / 2)) (x₁ : ℂ) :=
        AnalyticAt.comp_of_eq   hu1 (by fun_prop) rfl
      exact analyticAt_const.mul (ha.inv hu2)
    · exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (inv_ne_zero hu2)
  have hrel : ∀ x : ℝ, d₁ < x → x < d₂ → g ((x : ℂ) - (γ : ℂ)) = m x * g x := by
    intro x h1 h2
    have hxa : γ + 2 * η < x := lt_of_le_of_lt (by linarith) h1
    have hxb : x < Q γ := lt_of_lt_of_le h2 (by linarith)
    have hxδ : dist x x₁ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_left (x₁ - δ / 2) (γ + 2 * η)]
      · linarith [min_le_left (x₁ + δ / 2) (Q γ)]
    have hAx := (hδball hxδ).2
    have hl1 : γ / 2 < x - γ / 2 := by linarith
    have hl2 : x - γ / 2 < 2 / γ := by linarith
    have hls : 2 * Q γ + γ / 2 < x - γ / 2 + α₂ + α₃ := by linarith [hα₂.1, hα₃.1]
    have hseed := firstShift_real_of_unreflected P X M (α₁ := x - γ / 2) (α₂ := α₂) (α₃ := α₃)
      hγ hγ2 hμ hX hM (fun hH => (fun hH α₁ a₂ a₃ h1 h2 h3 h4 hs => gammaHalf_full_unreflected_formula hH a₂ a₃ hγ hμ hγ2 hX h1 h2 h3 h4 hs hM) hH (x - γ / 2) α₂ α₃ hl1 hl2 hα₂.2 hα₃.2 hls) hl1 hl2
      hα₂.2 hα₃.2 hls
    rw [show x - γ / 2 + γ / 2 = x by ring, show x - γ / 2 - γ / 2 = x - γ by ring,
      show ((x - γ / 2 : ℝ) : ℂ) = (x : ℂ) - γ / 2 by push_cast; ring] at hseed
    rw [show (x : ℂ) - (γ : ℂ) = ((x - γ : ℝ) : ℂ) by push_cast; ring,
      hgv (x - γ) (by linarith) (by linarith), hgv x (by linarith) hxb]
    simp only [hm]
    change A ((x : ℂ) - γ / 2) ≠ 0 at hAx
    rw [hseed]
    simp only [hA] at hAx ⊢
    generalize shiftCoeffA γ (γ / 2) ((x : ℂ) - γ / 2) (α₂ : ℂ) (α₃ : ℂ) = a at hAx ⊢
    field_simp
  -- the strip continuation
  obtain ⟨h, hh, G, hGm, hGg, hGrel⟩ := exists_meromorphicOn_strip_of_shift hd₁a hγ hd₁₂ hd₂b hWo hgd hmm (by linarith) hWab hm0 hrel
  -- the first shift near every point of the strip
  have hrel' : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
      G (z + ((γ / 2 : ℝ) : ℂ)) = (fun z => -(1 / (Real.pi * μ)) * A z) z *
        G (z + ((-(γ / 2) : ℝ) : ℂ)) := by
    intro w hw
    have hw' : w + ((γ / 2 : ℝ) : ℂ) ∈ horizontalStrip h := add_ofReal_mem_horizontalStrip _ hw
    have h1 := ShiftGluing.eventually_comp_add (z := w) (hGrel _ hw')
    have h2 := (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hAne) w
    filter_upwards [h1, h2] with z hz hAz
    have e1 : z + ((γ / 2 : ℝ) : ℂ) - (γ : ℂ) = z + ((-(γ / 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : z + ((γ / 2 : ℝ) : ℂ) - (γ : ℂ) / 2 = z := by push_cast; ring
    rw [e1] at hz
    simp only [hm, e2] at hz
    rw [hz]
    field_simp
  have hcut := cutoff_relation_codiscrete hh hrel'
  refine ⟨h / 2, half_pos hh, cutoffStrip (h / 2) G,
    meromorphicOn_cutoffStrip hGm (half_le_self hh.le), fun α h1 h2 => ?_, ?_⟩
  · rw [cutoffStrip_of_lt (by simp only [Complex.ofReal_im, abs_zero]; positivity), hGg α h1 h2]
    exact hgv α h1 h2
  · filter_upwards [hcut] with z hz
    convert hz using 2 <;> push_cast <;> ring_nf

end DOZZ.Proofs
