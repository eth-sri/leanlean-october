module

public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Correlations.Tails.UnpinnedCutoffIdentity
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Tails.WilliamsPolarMassLaw
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Correlations.Tails.StoppedMassMeasurability
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Circle mean of the regular equator pin. -/
def equatorCircleMean (z : ℂ) (r : ℝ) : ℝ :=
  ∫ w, Real.log (normPlus w) ∂circleMeasure z r

variable {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (z : ℂ) {P : Measure Ω} (r : ℝ)

/-- The regular circle pin differs from its center value by at most the circle radius. -/
theorem equator_circle_mean_abs_le :
    |equatorCircleMean z r - Real.log (normPlus z)| ≤ Real.exp (-r) := by
  unfold equatorCircleMean
  grind [CirclePotential.integral_circleMeasure_eq_circleAverage, continuous_log_normPlus.measurable, CirclePotential.abs_circleAverage_log_normPlus_sub_le, Real.exp_pos]

/-- Outside an insertion circle, averaging changes only the regular equator pin. -/
theorem retained_vertex_potential {x : ℂ} (hx : Real.exp (-r) ≤ ‖x - z‖) :
     ∫ v, gffKernel x v ∂circleMeasure z r  =
      Real.log (normPlus x / ‖x - z‖) + equatorCircleMean z r := by
  have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left ..)
  have hd  := lt_of_lt_of_le (Real.exp_pos _) hx
  rw [CirclePotential.integral_gffKernel_circleMeasure]
  unfold CirclePotential.innerPot
  rw [max_eq_left hx, Real.log_div hn.ne' hd.ne']
  have hmean : CirclePotential.regAvg .. = equatorCircleMean .. := (CirclePotential.integral_circleMeasure_eq_circleAverage z r continuous_log_normPlus.measurable).symm
  grind

/-- The source witness required by the uniform one-insertion theorem can be chosen before
the compact charge set and the admissible error exponent. -/
theorem exists_source_reflection_witness {X : Ω → Distr} {M : Ω → Measure ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧
        ∀ α , α < Q γ → IsReflectionData P γ α (B α) Z := by
  obtain ⟨A, hc, hA, hA0, hBp, hBn, hhalves, hZmeas, hAZ, hZ⟩ :=
    equatorGFF_lateral_GMC_decomposition hX hγ hγ2 hM
  let Z ω := lateralProjectedGMC γ (A ω) (M ω)
  have hsource : IsSourceLateralProjection P X γ M Z :=
    ⟨hX, hM, A, hc, hA, hA0, hBp, hBn, hhalves, hZmeas, hAZ,
      ae_of_all P fun _ => rfl⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family hsource hZ
  tauto

/-- A compact test supported in the open unit disk has a strict radial margin. -/
theorem compact_test_unit_margin {f : BoundedContinuousFunction ℂ ℝ} (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ Metric.ball 0 1) :
    ∃ ρ , ρ < 1 ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x, hx, hmax⟩ := hfc.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖x‖, ?_, fun y hy => hmax (subset_tsupport _ (Function.mem_support.mpr hy))⟩
    simpa using hfU hx
  · refine ⟨0, by norm_num, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, subset_tsupport _ (Function.mem_support.mpr hx)⟩)

/-- The unpinned source measure, carried by the open unit insertion chart. -/
def transferredMeasure (μ : Measure ℂ) (z : ℂ) (γ N : ℝ) : Measure ℂ :=
  ((μ.restrict (Metric.ball z 1)).withDensity (fun w => ENNReal.ofReal
    (Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))))).map (fun w => w-z)

def williamsCutMassCode (γ : ℝ)
    (p : ℝ × ((BrownianPath × BrownianPath) × Measure ℝ)) : ℝ≥0∞ :=
  stoppedReflectionMassCode γ
    ((negativeLastExitTime p.2.1.2 p.1,p.2.1),p.2.2)

theorem measurable_williamsCutMassCode :
    Measurable (williamsCutMassCode γ) := (measurable_stoppedReflectionMassCode γ).comp
                                      (((measurable_negativeLastExitTime_joint.comp
                                        (measurable_fst.prodMk measurable_snd.fst.snd)).prodMk measurable_snd.fst).prodMk
                                        measurable_snd.snd)

theorem williamsCutMassCode_eq {m : ℝ} {B : BrownianPath × BrownianPath} {Z : Measure ℝ} (hfin : ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    williamsCutMassCode γ (m,(B,Z)) =
      twoSidedReflectionCutMass γ m (fun _ : Unit => B) (fun _ : Unit => Z) () := stoppedReflectionMassCode_eq γ hfin

def williamsInputMassCode (γ : ℝ)
    (p : ℝ × ((BrownianPath × BrownianPath) × Measure ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ*p.1))*williamsCutMassCode γ p

theorem measurable_williamsInputMassCode :
    Measurable (williamsInputMassCode γ) :=
  ((measurable_fst.const_mul γ).exp.ennreal_ofReal).mul
    (measurable_williamsCutMassCode γ)

theorem independent_product_law {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : Ω → ℝ≥0∞} {g : Ξ → ℝ≥0∞} {S : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g R) (hS : AEMeasurable S P) (hl : P.map f = R.map g) :
    (P.prod P).map (fun q => S q.2*f q.1) =
      (R.prod P).map  fun q => S q.2*g q.1  := by
  have hfl : HasLaw f _ P := ⟨hf,rfl⟩
  have hgl : HasLaw g _ R := ⟨hg,hl.symm⟩
  have hSl : HasLaw S _ P := ⟨hS,rfl⟩
  have h₁ := hfl.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  have h₂ := hgl.comp (measurePreserving_fst (μ := R) (ν := P)).hasLaw
  have h₃ := hSl.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
  have h₄ := hSl.comp (measurePreserving_snd (μ := R) (ν := P)).hasLaw
  have hid₁ : IdentDistrib _ _ _ _ :=
    ⟨h₁.aemeasurable,h₂.aemeasurable,h₁.map_eq.trans h₂.map_eq.symm⟩
  exact ((hid₁.prodMk ⟨h₃.aemeasurable,h₄.aemeasurable,h₃.map_eq.trans h₄.map_eq.symm⟩ (indepFun_prod₀ hf hS) (indepFun_prod₀ hg hS)).comp (measurable_snd.mul measurable_fst)).map_eq

end DOZZ.Proofs
