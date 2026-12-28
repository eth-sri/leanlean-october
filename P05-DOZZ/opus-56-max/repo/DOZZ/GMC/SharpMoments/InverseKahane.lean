module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import DOZZ.GMC.SharpMoments.LaplaceBase
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.FieldChaosNegativePower
import DOZZ.GMC.Moments.WeightedCutoffSubunit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.Construction.RootedMarkedL1Limit

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- A measurable function with values in `[0, 1]` is integrable for a finite measure. -/
theorem gaussianSplit_integrable_of_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun y => by simp_all [Real.norm_of_nonneg (h0 y)])

variable {Ω : Type*} {b : ℂ} {f : ℝ → ℝ} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  {x : ℂ} (Xc : Ω → ℂ → ℝ → ℝ) (q γ : ℝ) {c : ℝ} (v : ℝ≥0) (u : ℝ) {n : ℕ} (A : Set ℂ) (r : ℝ)
  {R : ℝ} (ε : ℝ) {y : ℝ}

/-- The Gaussian lower-tail event `{w | γ w < -u}` is measurable. -/
theorem gaussianSplit_measurableSet_tail : MeasurableSet {w  | γ * w < -u} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-- The integrand of the inner Gaussian average is integrable. -/
theorem gaussianSplit_integrable_shift (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) :
    Integrable (fun w => f (y + γ * w)) (gaussianReal 0 v) :=
  gaussianSplit_integrable_of_bounds (hf.measurable.comp (by fun_prop)) (fun _ => hf0 _)
    fun _ => hf1 _

/-- Pointwise splitting: `f (y + γ w) ≤ 1_{γ w < -u} + f (y - u)`. -/
theorem gaussianSplit_pointwise (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (γ u y w : ℝ) :
    f (y + γ * w) ≤ {w  | γ * w < -u}.indicator 1 w + f (y - u) := by
  by_cases hw : γ * w < -u
  · have hmem : w ∈ {w  | _ < _} := hw
    rw [Set.indicator_of_mem hmem]
    have h1 := hf1 (y + γ * w)
    have h2 := hf0 (y - u)
    simp only [Pi.one_apply]
    linarith
  · have hnot : w ∉ {w  | _ < _} := hw
    rw [Set.indicator_of_notMem hnot]
    simpa using hf (by linarith)

/-- The inner Gaussian average is nonnegative. -/
theorem gaussianSplit_inner_nonneg (f : ℝ → ℝ) (hf0 : ∀ y, 0 ≤ f y) (γ : ℝ) (v : ℝ≥0)
    (y : ℝ) : 0 ≤ ∫ w, f (y + γ * w) ∂gaussianReal 0 v :=
  integral_nonneg fun _ => hf0 _

/-- The inner Gaussian average is at most one. -/
theorem gaussianSplit_inner_le_one (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (γ : ℝ) (v : ℝ≥0) (y : ℝ) :
    ∫ w, f (y + γ * w) ∂gaussianReal 0 v ≤ 1 := (integral_mono (gaussianSplit_integrable_shift γ v hf hf0 hf1) (integrable_const _)
                                                  fun _ => hf1 _).trans_eq (by simp)

/-- The inner Gaussian average is antitone in the base point. -/
theorem gaussianSplit_inner_antitone (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) :
    Antitone fun y => ∫ w, f (y + γ * w) ∂gaussianReal 0 v := fun y₁ y₂ h => integral_mono (gaussianSplit_integrable_shift γ v hf hf0 hf1)
                                                                         (gaussianSplit_integrable_shift γ v hf hf0 hf1) fun w => hf (by linarith)

/-- Abstract pointwise bound for the square of an antitone `[0, 1]`-valued function `ψ` that
satisfies `ψ (c - u) ≤ P + F`: on the tail event `{γ ξ < -u}` use `ψ ≤ 1`, and off it compare
`ψ (c + γ ξ)` with `ψ (c - u)`. -/
theorem gaussianSplit_sq_pointwise {ψ : ℝ → ℝ} (hψa : Antitone ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1) {P F : ℝ} (hε : 0 < ε) (hψ : ψ (c - u) ≤ P + F) (ξ : ℝ) :
    ψ (c + γ * ξ) ^ 2 ≤
      {ξ  | γ * ξ < -u}.indicator 1 ξ + ((1 + ε) * F ^ 2 + (1 + 1 / ε) * P ^ 2) := by
  have hnn : 0 ≤ (1 + ε) * F ^ 2 + (1 + 1 / ε) * P ^ 2 := by positivity
  by_cases hξ : γ * ξ < -u
  · have hmem : ξ ∈ {ξ  | _ < _} := hξ
    rw [Set.indicator_of_mem hmem]
    have hsq : ψ (c + γ * ξ) ^ 2 ≤ 1 := pow_le_one₀ (hψ0 _) (hψ1 _)
    simp only [Pi.one_apply]
    linarith
  · have hnot : ξ ∉ {ξ  | _ < _} := hξ
    rw [Set.indicator_of_notMem hnot, zero_add]
    exact (pow_le_pow_left₀ (hψ0 _) ((hψa (by linarith)).trans hψ) 2).trans ((show (P + F) ^ 2 ≤ (1 + 1 / ε) * P ^ 2 + (1 + ε) * F ^ 2 by
        have h : 0 ≤ (P - ε * F) ^ 2 / ε := by positivity
        have h' : (1 + 1 / ε) * P ^ 2 + (1 + ε) * F ^ 2 - (P + F) ^ 2 = (P - ε * F) ^ 2 / ε := by
          grind
        linarith).trans_eq (by ring))

/-- Two nested Gaussian averages of an antitone function bounded by one: away from Gaussian
lower-tail events of size `u` in each average, the shifts are at least `-u`. -/
theorem gaussianSplit_two_branch (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) (v₁ v₂ : ℝ≥0) (x a : ℝ) (hε : 0 < ε) :
     ∫ ξ, (∫ w, f (x + a + γ * ξ + γ * w) ∂gaussianReal 0 v₂) ^ 2 ∂gaussianReal 0 v₁  ≤
      (gaussianReal 0 v₁ {ξ | γ * ξ < -u}).toReal +
        (1 + ε) * f (x + a - 2 * u) ^ 2 +
        (1 + 1 / ε) *  (gaussianReal 0 v₂ {w | γ * w < -u}).toReal  ^ 2 := by
  have hB := gaussianSplit_measurableSet_tail γ u
  have hind : Integrable ({ξ  | _}.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v₁) :=
    (integrable_const _).indicator hB
  calc _
      ≤ ∫ ξ, ({ξ  | γ * ξ < -u}.indicator 1 ξ +
          ((1 + ε) * f (x + a - 2 * u) ^ 2 +
            (1 + 1 / ε) * ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal) ^ 2)) ∂gaussianReal 0 v₁ :=
        integral_mono (gaussianSplit_integrable_of_bounds (((gaussianSplit_inner_antitone γ v₂ hf hf0 hf1).measurable.comp
                                                             (by fun_prop)).pow_const 2) (fun _ => sq_nonneg _) fun ξ =>
                         pow_le_one₀ (gaussianSplit_inner_nonneg f hf0 γ v₂ (x + a + γ * ξ))
                           (gaussianSplit_inner_le_one f hf hf0 hf1 γ v₂ (x + a + γ * ξ))) (by fun_prop)
          (gaussianSplit_sq_pointwise γ u ε (gaussianSplit_inner_antitone γ v₂ hf hf0 hf1) (gaussianSplit_inner_nonneg f hf0 γ v₂) (gaussianSplit_inner_le_one f hf hf0 hf1 γ v₂) hε (by
   have h : ∫ w, f ((x + a - u) + γ * w) ∂gaussianReal 0 v₂ ≤ (gaussianReal 0 v₂ {w | γ * w < -u}).toReal + f ((x + a - u) - u) := by
       have hB := gaussianSplit_measurableSet_tail γ u
       have hind : Integrable ({w  | _}.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v₂) :=
         (integrable_const _).indicator hB
       exact (integral_mono (gaussianSplit_integrable_shift γ v₂ hf hf0 hf1)
               (by fun_prop) (gaussianSplit_pointwise f hf hf0 hf1 γ u _)).trans_eq (by simp [integral_add hind (integrable_const _), integral_indicator_one hB, Measure.real])
   grind))
    _ = (gaussianReal 0 v₁ {ξ | γ * ξ < -u}).toReal +
          ((1 + ε) * f (x + a - 2 * u) ^ 2 +
            (1 + 1 / ε) * ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal) ^ 2) := by
        simp [integral_add hind (integrable_const _), integral_indicator_one hB, Measure.real]
    _ = _ := by ring

/-- The Laplace transform of a subdisk mass is a Gaussian average of shifted reference Laplace
transforms at the source cutoff. -/
theorem cutoffLaplace_affine_ball_scaling (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) {a : ℂ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1) (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖x.1‖ + Real.exp (-r) ≤ 1) (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) :
    cutoffLaplace P Xc γ (r - Real.log c) (Metric.ball a (c * R)) y =
      ∫ w, cutoffLaplace P Xc γ r (Metric.ball 0 R)
        (y + 2 * Real.log c + γ ^ 2 / 2 * Real.log c + γ * w)
        ∂gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩ := by
  classical
  let G  := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let _  := hX.1
  let _  := ( ProbabilityTheory.instIsProbabilityMeasureGaussianReal ..  : IsProbabilityMeasure G)
  let scaleFactor : ℝ → ℝ := fun w =>
    c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 *  -Real.log c )
  have hscale : Measurable scaleFactor := by
    fun_prop
  let t : Ω → Fin 1 → ℝ := fun ω _ =>
    (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let s : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal
  have hLaw := regularizedGMC_affine_openBall_mass_law_CutoffScale hX γ hXc hc hc1 hR hRsmall hTsmall hsourceCut htargetCut
  let ψ : (Fin 1 → ℝ) → ℝ := fun v => Real.exp (- Real.exp y  * v 0)
  have hψ : Measurable ψ := by
    fun_prop
  -- Integrals of `ψ` against the two equal laws agree.
  rw [show cutoffLaplace .. =
      ∫ v, ψ v ∂Measure.map .. by
      rw [integral_map (show Measurable t by
          rw [measurable_pi_iff]
          intro _
          exact measurable_regularizedGMC_apply_toReal hX hXc Metric.isOpen_ball.measurableSet γ _).aemeasurable hψ.aestronglyMeasurable]
      rfl, show  ∫ v, ψ v ∂Measure.map ..  = ∫ v, ψ v ∂Measure.map s (P.prod G) by grind, show  ∫ v, ψ v ∂Measure.map ..  =
      ∫ q, Real.exp _ ∂P.prod G by
      rw [integral_map (show Measurable s by
          rw [measurable_pi_iff]
          intro _
          exact (hscale.comp measurable_snd).mul
            ((measurable_regularizedGMC_apply_toReal hX hXc Metric.isOpen_ball.measurableSet γ r).comp measurable_fst)).aemeasurable hψ.aestronglyMeasurable], integral_prod_symm   _ (by
      refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp (((hscale.comp measurable_snd).mul
                                      ((measurable_regularizedGMC_apply_toReal hX hXc Metric.isOpen_ball.measurableSet γ r).comp
                                        measurable_fst)).const_mul _)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply cutoffLaplace_integrand_le_one (by positivity)
        positivity)]
  apply integral_congr_ae
  filter_upwards [] with w
  apply integral_congr_ae
  filter_upwards [] with ω
  congr 1
  have hexp : Real.exp y * scaleFactor w =
      Real.exp (y + 2 * Real.log c + γ ^ 2 / 2 * Real.log c + γ * w) := by
    dsimp [scaleFactor]
    rw [show c ^ 2 = Real.exp (2 * Real.log c) by
      rw [show (2 : ℝ) * Real.log c = Real.log c + Real.log c by ring, Real.exp_add,
        Real.exp_log hc]
      ring, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  grind

/-- Center of the left subdisk. -/
def invSubCenterLeft : ℂ := ((-(1 / 16) : ℝ) : ℂ)

/-- Center of the right subdisk. -/
def invSubCenterRight : ℂ := (((1 / 16) : ℝ) : ℂ)

theorem norm_invSubCenterLeft : ‖invSubCenterLeft‖ = 1 / 16 := by
  simp [invSubCenterLeft]

theorem norm_invSubCenterRight : ‖invSubCenterRight‖ = 1 / 16 := by
  simp [invSubCenterRight]

/-- The Gaussian lower tail of a scaled centered Gaussian, in real form. -/
theorem gaussianReal_scaled_lower_tail_toReal (hv : 0 < v) (hγ : 0 < γ) (hu : 0 ≤ u) :
    (gaussianReal 0 v {ξ | γ * ξ < -u}).toReal ≤ Real.exp (-u ^ 2 / (2 * γ ^ 2 * v)) := by
  rw [show {ξ  | γ * ξ < -u} = Set.Iio (-u / γ) by
      ext ξ
      change _ < _ ↔ ξ < _
      rw [lt_div_iff₀ hγ]
      grind]
  have h := gaussianReal_lower_tail_bound (b := -u / γ) v hv (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)
  rw [show -(-u / γ) ^ 2 / (2 * v) = -u ^ 2 / (2 * γ ^ 2 * v) by field_simp] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- Uniformly in the cutoff, the Laplace transform of a reference-ball mass stays a fixed amount
below one up to a doubly exponentially small error. -/
theorem cutoffLaplace_apriori (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) (hγ : 0 < γ) (hγ2 : γ < 2) (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∃ π₀ , 0 < π₀ ∧ ∀ r , 0 ≤ r → ∀ x ,
      cutoffLaplace P Xc γ r (Metric.ball 0 R) x ≤
        1 - π₀ + Real.exp (- Real.exp x  *
          ( 1 / 2  * (gmcReferenceMeasure (Metric.ball 0 R)).toReal)) := by
  let _ : IsProbabilityMeasure P := hX.1
  set D : Set ℂ := Metric.ball _ R with hDdef
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  obtain ⟨p, hp, hpc⟩ := gmc_subcritical_higher_order_exists hγ hγ2
  obtain ⟨C, hC, hCbound⟩ := regularizedGMC_reference_positive_moment_uniform      hX hXc hγ hpc hR hRsmall hp
  obtain ⟨π₀, hπ₀, hprob⟩ := (show ∃ π₀ , 0 < π₀ ∧ ∀ r : ℝ, gmcMassMoment P (regularizedGMC P Xc γ r) D p ≤ C → ENNReal.ofReal π₀ ≤ P {ω | ENNReal.ofReal ((1 / 2) * (gmcReferenceMeasure D).toReal) < regularizedGMC P Xc γ r ω D} by
      let _  := hX.1
      set σ : ℝ := (gmcReferenceMeasure D).toReal with hσdef
      have hσ : 0 < σ := ENNReal.toReal_pos (gmc_reference_ball_intensity_pos hR (by linarith)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ D)))
      set K : ℝ := C.toReal + 1 with hKdef
      have hK : 0 < K := by positivity
      refine ⟨((1 - 1 / 2) * σ) ^ (p / (p - 1)) / K ^ (1 / (p - 1)), ?_, fun r hr => (paley_zygmund_lintegral (P := P) (Z := fun ω => regularizedGMC P Xc γ r ω D) (p := p) (m := σ) (K := K) ((Measure.measurable_coe hD).comp (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc)).aemeasurable hp (by norm_num) (by norm_num) hσ hK (by
                                                                                    rw [show ∫⁻ ω, regularizedGMC P Xc γ r ω D ∂P = gmcReferenceMeasure D by
                                                                                        have h := regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) γ r hX hXc (measurable_one.indicator hD)
                                                                                        simp_all, hσdef,
                                                                                      ENNReal.ofReal_toReal (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ D)))]) ((rfl.trans_le hr).trans ((ENNReal.ofReal_toReal hC.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))))⟩
      positivity)
  refine ⟨π₀, hπ₀, fun r hr x => ?_⟩
  set h : ℝ := (1 / 2) * (gmcReferenceMeasure D).toReal with hhdef
  let m : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D).toReal
  let E : Set Ω := {ω | h < m ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_regularizedGMC_apply_toReal (P := P) (X := X) (Xc := Xc) (A := D) hX hXc hD ..)
  -- the ENNReal event is contained in `E` up to the null set where the mass is infinite
  have hPEreal : π₀ ≤ P.real E := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).mp ((hprob r (hCbound r hr)).trans (measure_mono_ae (by
                                                                       filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ r)] with ω hω hlt
                                                                       exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (by simp)).mp hlt)))
  have hpoint ω : Real.exp (-(Real.exp x) * m ω) ≤
      Eᶜ.indicator 1 ω + Real.exp (-(Real.exp x) * h) := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), zero_add]
      apply Real.exp_le_exp.mpr
      have : h ≤ _ := le_of_lt hω
      nlinarith [Real.exp_pos x]
    · rw [Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply]
      have h1 : Real.exp (_ * m ω) ≤ 1 :=
        cutoffLaplace_integrand_le_one (Real.exp_pos x).le ENNReal.toReal_nonneg
      grind [Real.exp_pos]
  have hint2 : Integrable (fun ω => Eᶜ.indicator (1 : _) ω +
      Real.exp (-(Real.exp x) * h)) P :=
    ((integrable_const 1).indicator hE.compl).add (integrable_const _)
  calc _ ≤ _ := rfl.trans_le ((integral_mono (integrable_cutoffLaplace_integrand     hX hXc (by positivity) hD γ r) hint2 hpoint).trans_eq (by
rw [integral_add ((integrable_const 1).indicator hE.compl) (integrable_const _),
integral_indicator_one hE.compl, integral_const, probReal_univ, one_smul]))
    _ = 1 - P.real E + Real.exp (-(Real.exp x) * h) := by
        rw [probReal_compl_eq_one_sub hE]
    _ ≤ _ := by linarith

/-- The `n`-th layer of the discrete layer cake: the weight `e^{q (n+1)}` on the level set
`{w ≤ e^{-n}}`. -/
def stretchedTail_layer (q : ℝ) (n : ℕ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  {w : ℝ≥0∞ | w ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))}.indicator
    (fun _ => ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1)))) v

/-- On its level set a layer equals its weight. -/
theorem stretchedTail_layer_of_le {v : ℝ≥0∞} (hv : v ≤ ENNReal.ofReal (Real.exp (-n))) :
    stretchedTail_layer q n v = ENNReal.ofReal (Real.exp (q * (n + 1))) :=
  Set.indicator_of_mem (s := {w  | w ≤ ENNReal.ofReal _}) hv _

/-- Pointwise layer-cake bound: `v ^ (-q)` is at most `1` plus the weighted indicators of the
levels `{w ≤ e^{-n}}`. -/
theorem stretchedTail_rpow_neg_le (hq : 0 < q) {v : ℝ≥0∞} :
    v ^ (-q) ≤ 1 + ∑' n , stretchedTail_layer q n v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have hsum : ∑' n , stretchedTail_layer q n 0 = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [stretchedTail_layer_of_le q zero_le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    simp_all
  rcases eq_or_ne v ⊤ with rfl | hvt
  · simp_all
  · by_cases hv1 : 1 ≤ v
    · exact (ENNReal.rpow_le_one_of_one_le_of_neg hv1 (neg_lt_zero.2 hq)).trans le_self_add
    · obtain ⟨r, hr, rfl⟩ : ∃ r , 0 < r ∧ ENNReal.ofReal r = v :=
        ⟨v.toReal, ENNReal.toReal_pos hv0 hvt, ENNReal.ofReal_toReal hvt⟩
      obtain ⟨n, hn1, hn2⟩ :=  show ∃ n : ℕ, r ≤ Real.exp (-n) ∧ r ^ (-q) ≤ Real.exp (q * (n + 1)) by
          have ht0 : 0 ≤ -Real.log r := by
            have  := Real.log_nonpos hr.le (ENNReal.ofReal_lt_one.1 (not_le.1 hv1)).le
            linarith
          refine ⟨⌊-Real.log r⌋₊, ?_, ?_⟩
          · grind [Nat.floor_le, Real.exp_log, Real.exp_le_exp]
          · have h2 : _ < (⌊-Real.log r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            calc _ = Real.exp (-Real.log r * q) := by
                  simp [Real.rpow_def_of_pos hr]
              _ ≤ _ := by
                  apply Real.exp_le_exp.2
                  rw [mul_comm q]
                  gcongr 
      exact ((ENNReal.ofReal_rpow_of_pos hr).trans_le ((ENNReal.ofReal_le_ofReal hn2).trans_eq (stretchedTail_layer_of_le q (ENNReal.ofReal_le_ofReal hn1)).symm)).trans ((ENNReal.le_tsum (f := fun k : ℕ => stretchedTail_layer q k _) n).trans le_add_self)

/-- The integral of the `n`-th layer composed with `m` is its weight times the small-ball
probability `P {m ≤ e^{-n}}`. -/
theorem stretchedTail_lintegral_layer {m : Ω → ℝ≥0∞} (hm : AEMeasurable m P) :
    ∫⁻ ω, stretchedTail_layer q n (m ω) ∂P =
      ENNReal.ofReal (Real.exp (q * (n + 1))) *
        P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-n))} := by
  have hs : NullMeasurableSet {ω | _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))} P :=
    hm.nullMeasurable measurableSet_Iic
  rw [← lintegral_indicator_const₀ hs]
  rfl

/-- The `n`-th term of the dominating series: `e^{q (n+1)} * (max C 0 * exp (-d n^β))`. -/
def stretchedTail_term (C d β q : ℝ) (n : ℕ) : ℝ :=
  Real.exp (q * ((n : ℝ) + 1)) * (max C 0 * Real.exp (-d * (n : ℝ) ^ β))

/-- The terms of the dominating series are nonnegative. -/
theorem stretchedTail_term_nonneg (C d β q : ℝ) (n : ℕ) : 0 ≤ stretchedTail_term C d β q n :=
  mul_nonneg (by positivity) (by positivity)

/-- The tail hypothesis at level `n` bounds the `n`-th weighted probability by the `n`-th term of
the dominating series. -/
theorem stretchedTail_term_le {C d β : ℝ} {p : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal (C * Real.exp (-d * n ^ β))) :
    ENNReal.ofReal (Real.exp (q * (n + 1))) * p ≤
      ENNReal.ofReal (stretchedTail_term C d β q n) := (mul_le_mul_right hp _).trans ((ENNReal.ofReal_mul (by positivity)).symm.trans_le (by
                                               refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
                                               bound))

/-- A stretched-exponential bound on small-ball probabilities gives every negative moment, with a
bound depending only on the tail constants and the order. -/
theorem lintegral_rpow_neg_le_of_stretched_tail (C : ℝ) {d β q : ℝ} (hd : 0 < d) (hβ : 1 < β) (hq : 0 < q) :
    ∃ K : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      m, AEMeasurable m P →
      (∀ x , 0 ≤ x → P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-x))} ≤
        ENNReal.ofReal (C * Real.exp (-d * x ^ β))) →
      ∫⁻ ω, m ω ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  refine ⟨1 + ∑' n , stretchedTail_term C d β q n, ?_⟩
  intro Ω _ P _ m hm htail
  exact ((show _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal _ * P _ from ((lintegral_mono fun ω => stretchedTail_rpow_neg_le q hq).trans_eq (by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
  lintegral_tsum (show ∀ (n : ℕ), AEMeasurable (fun ω => stretchedTail_layer q n (m ω)) P from fun n => (measurable_const.indicator measurableSet_Iic).comp_aemeasurable hm)])).trans_eq (by grind [stretchedTail_lintegral_layer])).trans (add_le_add_right (ENNReal.tsum_le_tsum fun n =>
stretchedTail_term_le (C := C) (d := d) (β := β) (n := n) q (htail n (Nat.cast_nonneg n))) _)).trans_eq (by
          rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg (stretchedTail_term_nonneg C d β q)),
            ENNReal.ofReal_tsum_of_nonneg (stretchedTail_term_nonneg C d β q) (show Summable (stretchedTail_term C d β q) by
              refine Summable.of_norm_bounded_eventually_nat
                (g := fun n : ℕ => max C 0 * Real.exp _) (Real.summable_exp_neg_nat.mul_left _) ?_
              filter_upwards [(show ∀ᶠ n : ℕ in atTop, q * ((n : ℝ) + 1) + -d * (n : ℝ) ^ β ≤ -(n : ℝ) by
                  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - 1)) atTop atTop :=
                    (tendsto_rpow_atTop (sub_pos.2 hβ)).comp tendsto_natCast_atTop_atTop
                  filter_upwards [hpow.eventually_ge_atTop ((2 * q + 1) / d), eventually_ge_atTop 1] with n hn hn1
                  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1'
                  have hsplit : (n : ℝ) ^ β = (n : ℝ) ^ (β - 1) * n := by
                    have h := Real.rpow_add_one hn0.ne' (β - 1)
                    grind
                  have h1 : 2 * q + 1 ≤ d * (n : ℝ) ^ (β - 1) := by
                    rw [div_le_iff₀ hd] at hn
                    linarith
                  nlinarith)] with n hn
              rw [Real.norm_of_nonneg (stretchedTail_term_nonneg ..)]
              exact Eq.trans_le (by
                      rw [stretchedTail_term, Real.exp_add]
                      ring) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hn) (by positivity))),
            ENNReal.ofReal_one])

/-- The supremum over cutoffs of the reference Laplace transforms. -/
def cutoffLaplaceSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (A : Set ℂ) (x : ℝ) : ℝ :=
  ⨆ r : Set.Ici (0 : ℝ), cutoffLaplace P Xc γ r A x

theorem le_cutoffLaplaceSup (hX : IsEquatorGFF P X) (hr : 0 ≤ r) (x : ℝ) :
    cutoffLaplace P Xc γ r A x ≤ cutoffLaplaceSup P Xc γ A x :=
  le_ciSup (show BddAbove (Set.range fun r : Set.Ici (0 : ℝ) => cutoffLaplace P Xc γ r A x) from ⟨1, by rintro _ ⟨r, rfl⟩; apply cutoffLaplace_le_one <;> assumption⟩) ⟨r, hr⟩

theorem cutoffLaplaceSup_le_of_forall {x b : ℝ} (h : ∀ r , 0 ≤ r → cutoffLaplace P Xc γ r A x ≤ b) :
    cutoffLaplaceSup P Xc γ A x ≤ b :=
  ciSup_le fun r => h r r.2

/-- The supremum Laplace transform satisfies the quadratic recursion with a Gaussian error. -/
theorem cutoffLaplaceSup_recursion (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hXc : IsCircleAverage P X Xc) (C : ℝ≥0) (hC : 0 < C) (h2B : ∀ r , Real.log 4 + 1 ≤ r → ∀ x ,
      cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
        ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) *
          cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C) (hε : 0 < ε) {A₂ c₂ : ℝ} (hc₂ : 0 < c₂) (hbase : ∀ r , 0 ≤ r → r ≤ Real.log 4 + 1 → ∀ x , 0 ≤ x →
      cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤ A₂ * Real.exp (-c₂ * x ^ 2)) :
    ∃ A c , 0 ≤ A ∧ 0 < c ∧ ∀ x , 0 ≤ x →
      cutoffLaplaceSup P Xc γ (Metric.ball 0 (1 / 8)) x ≤
        A * Real.exp (-c * x ^ 2) + (1 + ε) * cutoffLaplaceSup P Xc γ (Metric.ball 0 (1 / 8))
          (3 / 4 * x - -(2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) -
            γ ^ 2 * C / 2)) ^ 2 := by
  set D : Set ℂ := Metric.ball _ _ with hD
  set a : ℝ := 2 * Real.log _ + γ ^ 2 / 2 * Real.log _ - γ ^ 2 * C / 2 with ha
  set k₁ : ℝ := 1 / (128 * γ ^ 2 * C) with hk₁
  set k₂ : ℝ := 1 / (64 * γ ^ 2 * Real.log 4) with hk₂
  set c : ℝ := min c₂ (min k₁ k₂) with hc
  set A : ℝ := 1 + (1 + 1 / ε) + |A₂| with hA
  have hεinv : 0 ≤ 1 / ε := by positivity
  refine ⟨A, c, by positivity, by positivity, fun x hx => ?_⟩
  have hdecay : ∀ k : ℝ, c ≤ k → Real.exp (-k * x ^ 2) ≤ Real.exp (-c * x ^ 2) := by
    bound
  refine cutoffLaplaceSup_le_of_forall (P := P) (x := x) Xc γ D fun r hr => ?_
  by_cases hrbig : Real.log 4 + 1 ≤ r
  · have hstep : cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤ Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) + (1 + 1 / ε) * Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) + (1 + ε) * cutoffLaplace P Xc γ (r - Real.log 4) (Metric.ball 0 (1 / 8)) (3 / 4 * x + (2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) - γ ^ 2 * C / 2)) ^ 2 := by
        set L' : ℝ → ℝ := cutoffLaplace P Xc γ (r - Real.log 4) _ with hL'
        set v₂ : ℝ≥0 := ⟨-Real.log (1 / 4), neg_nonneg.mpr (Real.log_nonpos (by norm_num)
          (by norm_num))⟩ with hv₂
        set c₁ : ℝ := 2 * Real.log _ + γ ^ 2 / 2 * Real.log _ with hc₁
        set a : ℝ := c₁ - γ ^ 2 * C / 2 with ha
        have hsub (b : ℂ) : ‖b‖ = 1 / 16 → ∀ y,
            cutoffLaplace P Xc γ r (Metric.ball b (1 / 4 * (1 / 8))) y =
              ∫ w, L' (y + c₁ + γ * w) ∂gaussianReal 0 v₂ := by
          intro hb y
          rw [show cutoffLaplace P Xc γ r (Metric.ball b (1 / 4 * (1 / 8))) y = ∫ w, cutoffLaplace P Xc γ (r - Real.log 4) (Metric.ball 0 (1 / 8)) (y + 2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) + γ * w) ∂gaussianReal 0 ⟨-Real.log (1 / 4), neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))⟩ by
              have hlog : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
                simp
              have hexp : Real.exp (-(r - Real.log 4)) ≤ 1 / 2 := by
                have h1 : Real.exp (-(r - Real.log 4)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
                grind [Real.add_one_le_exp, Real.exp_neg, inv_le_comm₀, Real.exp_pos]
              have hexp2 : Real.exp (-r) ≤ 1 / 2 := by
                have : Real.exp (-r) ≤ Real.exp (-(r - Real.log 4)) :=
                  Real.exp_le_exp.mpr (by grind [Real.log_nonneg])
                linarith
              have h := cutoffLaplace_affine_ball_scaling (P := P) (X := X) (y := y) (a := b) (c := 1 / 4) (R := 1 / 8) (r := r - Real.log 4) Xc γ hX hXc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
                  intro x
                  have hx : ‖x.1‖ ≤ 1 / 8 := by simpa using x.2
                  linarith) (by
                  intro x
                  have hx : ‖x.1‖ ≤ 1 / 8 := by simpa using x.2
                  rw [show r - Real.log 4 - Real.log _ = r by simp]
                  have hnorm : ‖b + (1 / 4 : ℝ) • x.1‖ ≤ 1 / 16 + 1 / 4 * (1 / 8) := by
                    calc ‖b + (1 / 4 : ℝ) • x.1‖ ≤ ‖b‖ + 1 / 4 * ‖x.1‖ := (norm_add_le _ _).trans_eq (by simp)
                      _ ≤ 1 / 16 + 1 / 4 * (1 / 8) := by linarith
                  linarith)
              grind]
          grind
        have hprod (ξ : ℝ) : cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
                (x + γ * ξ - γ ^ 2 * C / 2) *
              cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
                (x + γ * ξ - γ ^ 2 * C / 2) =
            (∫ w, L' (x + a + γ * ξ + γ * w) ∂gaussianReal 0 v₂) ^ 2 := by
          have harg : ∀ w : ℝ, x + γ * ξ - γ ^ 2 * C / 2 + c₁ + γ * w = x + a + γ * ξ + γ * w := by
            grind
          rw [hsub _ norm_invSubCenterLeft, hsub _ norm_invSubCenterRight, integral_congr_ae (ae_of_all _ fun w => congrArg L' (harg w)), sq]
        have hmain : cutoffLaplace P Xc γ r _ x ≤
            ∫ ξ, (∫ w, L' _ ∂gaussianReal 0 v₂) ^ 2 ∂gaussianReal 0 C :=
          ((h2B r hrbig) x).trans_eq (integral_congr_ae (ae_of_all _ hprod))
        have hsplit := gaussianSplit_two_branch (f := L') γ (x / 8) ε (cutoffLaplace_antitone (P := P) (X := X) (Xc := Xc) hX hXc Metric.isOpen_ball.measurableSet γ _) (cutoffLaplace_nonneg P Xc γ _ _) (cutoffLaplace_le_one P X hX Xc γ _ _) C v₂ x a hε
        have htail₁ := gaussianReal_scaled_lower_tail_toReal γ C (x / 8) hC hγ (by positivity)
        have hv₂val : ((v₂ : ℝ≥0) : ℝ) = Real.log 4 := by
          rw [hv₂]
          change -Real.log _ = _
          simp
        have htail₂ := gaussianReal_scaled_lower_tail_toReal γ v₂ (x / 8) (by
            rw [← NNReal.coe_pos, hv₂val]
            positivity) hγ (by positivity)
        rw [hv₂val] at htail₂
        have hT₁ : Real.exp (-(x / 8) ^ 2 / (2 * γ ^ 2 * C)) = Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) := by
          congr 1
          ring
        have hsq₂ : (gaussianReal 0 v₂ {w | γ * w < -(x / 8)}).toReal ^ 2 ≤
            Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) := by
          rw [← show Real.exp (-(x / 8) ^ 2 / (2 * γ ^ 2 * Real.log 4)) ^ 2 =
            Real.exp _ by
              rw [← Real.exp_nat_mul]
              congr 1
              ring]
          exact pow_le_pow_left₀ ENNReal.toReal_nonneg htail₂ 2
        rw [show x + a - 2 * (x / 8) =
            3 / 4 * x + (2 * Real.log _ + γ ^ 2 / 2 * Real.log _ - γ ^ 2 * C / 2) by
            rw [ha, hc₁]
            ring] at hsplit
        have hcoef : 0 ≤ 1 + 1 / ε := by positivity
        nlinarith
    have h1 : Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) ≤ Real.exp (-c * x ^ 2) := by
      rw [show -x ^ 2 / (128 * γ ^ 2 * C) = -k₁ * x ^ 2 by rw [hk₁]; ring]
      exact hdecay k₁ ((min_le_right _ _).trans (by simp))
    have h2 : Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) ≤ Real.exp (-c * x ^ 2) := by
      rw [show -x ^ 2 / (64 * γ ^ 2 * Real.log 4) = -k₂ * x ^ 2 by rw [hk₂]; ring]
      exact hdecay k₂ ((min_le_right _ _).trans (by simp))
    have h3 := (show ∀ r : ℝ, 1 ≤ r →
      cutoffLaplace P Xc γ r D _ ^ 2 ≤
        cutoffLaplaceSup P Xc γ D (3 / 4 * x - -a) ^ 2 by
        intro r hr
        rw [show 3 / 4 * x - -a = 3 / 4 * x + a by ring]
        exact pow_le_pow_left₀ (cutoffLaplace_nonneg P Xc γ r D _)
          (le_cutoffLaplaceSup (P := P) (X := X) Xc γ D r hX (by linarith) _) 2) (r - Real.log 4) (by linarith)
    have hA₂ : 0 ≤ |A₂| * Real.exp (-c * x ^ 2) := mul_nonneg (abs_nonneg _) (by positivity)
    nlinarith
  · have hb := hbase r hr (by linarith) x hx
    have hA₂ : A₂ * Real.exp _ ≤ |A₂| * Real.exp _ := (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_left (hdecay c₂ (min_le_left _ _)) (abs_nonneg _))
    have hAle : |A₂| * Real.exp (-c * x ^ 2) ≤ A * Real.exp (-c * x ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hA]
      linarith
    have hε1 : 0 ≤ (1 + ε) * cutoffLaplaceSup P Xc γ D (3 / 4 * x - -a) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

theorem laplaceProduct_integrand_bound {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) :
    ‖Real.exp (-s * m)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- The covariance bound across the two subdisks. -/
def invSepConst : ℝ≥0 :=
  ⟨Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8)), by
    have h1 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log (1 + 1 / 8) := Real.log_nonneg (by norm_num)
    linarith⟩

variable (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) (hb : ‖b‖ = 1 / 16)
  (hx : x ∈ Metric.ball b (1 / 4 * (1 / 8)))

include hb hx in
theorem norm_le_of_mem_invSub : ‖x‖ ≤ 1 / 8 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have := norm_le_norm_add_norm_sub' x b
  linarith

theorem invSub_sep {y : ℂ} (hx : x ∈ Metric.ball invSubCenterLeft (1 / 4 * (1 / 8))) (hy : y ∈ Metric.ball invSubCenterRight (1 / 4 * (1 / 8))) : 1 / 16 ≤ ‖x - y‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  have hc : ‖invSubCenterLeft - invSubCenterRight‖ = 1 / 8 := by
    rw [invSubCenterLeft, invSubCenterRight, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  have h := norm_sub_le_norm_sub_add_norm_sub invSubCenterLeft x y
  have hxl : ‖invSubCenterLeft - x‖ = ‖x - invSubCenterLeft‖ := norm_sub_rev ..
  have hlr := norm_sub_le_norm_sub_add_norm_sub invSubCenterLeft y invSubCenterRight
  linarith

theorem invSub_disjoint :
    Disjoint (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
      (Metric.ball invSubCenterRight (1 / 4 * (1 / 8))) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have := invSub_sep hx hx'
  simp at this
  linarith

include hX hXc in
/-- The circle covariance between the two subdisks is at most `invSepConst`. -/
theorem circleField_covariance_le_invSepConst (hr : 0 ≤ r) {y : ℂ} (hx : x ∈ Metric.ball invSubCenterLeft (1 / 4 * (1 / 8))) (hy : y ∈ Metric.ball invSubCenterRight (1 / 4 * (1 / 8))) :
    ∫ ω, Xc ω x r * Xc ω y r ∂P ≤ invSepConst := by
  have h := circleField_covariance_le_log hX hXc r x y (norm_le_of_mem_invSub norm_invSubCenterLeft hx) (norm_le_of_mem_invSub norm_invSubCenterRight hy) (by norm_num) hr
  have hmax : _ ≤ max _ (Real.exp (-r)) := le_max_of_le_left (invSub_sep hx hy)
  have hlog : Real.log (1 / max ‖x - y‖ (Real.exp (-r))) ≤ Real.log 16 := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by linarith)]
    linarith
  change _ ≤ Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8))
  linarith

include hb hx in
theorem norm_lt_of_mem_invSub : ‖x‖ < 1 / 8 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  calc _ ≤ ‖b‖ + ‖x - b‖ := by
        grind [norm_add_le, add_sub_cancel]
    _ < _ := by linarith

/-- The two-branch inequality at every cutoff: Kahane's Laplace comparison with two independent
copies of the circle field on the subdisks and a common scalar of variance `invSepConst`. -/
theorem cutoffLaplace_twoBranch
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) (hr : 0 ≤ r) (x : ℝ) :
    cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
      ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * invSepConst / 2) *
        cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * invSepConst / 2) ∂gaussianReal 0 invSepConst := by
  classical
  let _  := hX.1
  have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  set C : ℝ≥0 := invSepConst with hCdef
  set D : Set ℂ := Metric.ball _ _ with hDdef
  set D₁ : Set ℂ := Metric.ball invSubCenterLeft _ with hD₁def
  set D₂ : Set ℂ := Metric.ball invSubCenterRight _ with hD₂def
  set U : Set ℂ := D₁ ∪ D₂ with hUdef
  have hD₁ : MeasurableSet D₁ := Metric.isOpen_ball.measurableSet
  have hD₂ : MeasurableSet D₂ := Metric.isOpen_ball.measurableSet
  have hU : MeasurableSet U := hD₁.union hD₂
  have hfin := regularizedGMC_finite_ae P X hX Xc hXc γ r
  -- Step 1: shrinking the disk to the two subdisks increases the Laplace transform
  set Φ : Ω → ℂ → ℝ := fun ω z => Xc ω z r with hΦdef
  have hΦ : IsCenteredGaussianField P Φ := circleAverage_isCenteredGaussianField (P := P) (X := X) (Xc := Xc) hX hXc r
  set PY : Measure _ := P.prod (P.prod (gaussianReal 0 C)) with hPY
  set νM : Measure ℂ := gmcReferenceMeasure.restrict U with hνM
  set ν : FiniteMeasure ℂ := ⟨νM, by infer_instance⟩ with hνdef
  have hσpos : gmcReferenceMeasure D₁ ≠ 0 := by
    have hpos := gmc_reference_ball_intensity_pos (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 8))
      (by norm_num)
    intro hzero
    -- translate positivity: reference density is `1` on the unit disk, so mass is volume
    have hv1 : gmcReferenceMeasure D₁ = volume D₁ := by
      simpa using (congrArg (fun μ : Measure ℂ => μ Set.univ) (gmcReferenceMeasure_restrict_unit_chart (O := D₁) hD₁ fun z hz =>
                                                  (norm_le_of_mem_invSub norm_invSubCenterLeft hz).trans (by norm_num)))
    have hv0 : gmcReferenceMeasure (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8))) =
        volume (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8))) := by
      simpa using (congrArg (fun μ : Measure ℂ => μ Set.univ) (gmcReferenceMeasure_restrict_unit_chart (O := (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8)))) Metric.isOpen_ball.measurableSet fun z hz => by
                                                    grind [Metric.mem_ball, dist_zero_right]))
    simp_all
  have hK := kahane_field_laplace (PY := PY) ν _ measurable_const γ ⟨1, fun _ => le_rfl⟩ hΦ (by
      refine ⟨show Measurable (fun p : (Ω × Ω × ℝ) × (ℂ) => gluedField Φ D₁ p.1 p.2) from (((hΦ.1.comp (by fun_prop : Measurable fun p : (Ω × Ω × ℝ) × (ℂ) => (p.1.1, p.2))).indicator (measurable_snd hD₁)).add ((hΦ.1.comp (by fun_prop : Measurable fun p : (Ω × Ω × ℝ) × (ℂ) => (p.1.2.1, p.2))).indicator (measurable_snd hD₁.compl))).add (by fun_prop), fun n x => ?_⟩
      have h := isCenteredJointlyGaussian_prod_add (P₁ := P) (centeredJointlyGaussian_coordinate_mul (P := P) (hΦ.2 n x) fun i => D₁.indicator (fun _ => (1 : ℝ)) (x i)) (isCenteredJointlyGaussian_prod_add (P₁ := P) (centeredJointlyGaussian_coordinate_mul (P := P) (hΦ.2 n x) fun i => D₁ᶜ.indicator (fun _ => (1 : ℝ)) (x i)) (gluedField_scalar_mul (ι := Fin n) C fun _ => 1))
      grind [gluedField_eq_add, gluedField_indicator_eq_mul]) (by
      filter_upwards [(by
          rw [show ((ν : Measure ℂ).prod (ν : Measure ℂ)) =
            (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict (U ×ˢ U) by
              simp_all [Measure.prod_restrict]]
          filter_upwards [ae_restrict_mem (hU.prod hU)] with xy hxy
          assumption)] with xy ⟨hx, hy⟩
      have hC0 : (0 : ℝ) ≤ C := C.2
      by_cases hx1 : xy.1 ∈ D₁ <;> by_cases hy1 : xy.2 ∈ D₁
      · grind [gluedField_covariance_of_mem_of_mem]
      · grind [gluedField_covariance_of_mem_of_notMem, circleField_covariance_le_invSepConst]
      · rw [show ∫ q, gluedField Φ D₁ q xy.1 * gluedField Φ D₁ q xy.2 ∂PY =
            ∫ q, gluedField Φ D₁ q xy.2 * gluedField Φ D₁ q xy.1 ∂PY by grind, gluedField_covariance_of_mem_of_notMem (P := P) (Φ := Φ) hΦ D₁ C _ hy1 hx1]
        have h := circleField_covariance_le_invSepConst (P := P) (X := X) Xc r hX hXc hr hy1 (hx.resolve_left hx1)
        grind
      grind [gluedField_covariance_of_notMem_of_notMem]) (by
      filter_upwards [] with z
      have hC0 : (0 : ℝ) ≤ C := C.2
      simp only [pow_two]
      by_cases hz : z ∈ D₁
      · grind [gluedField_covariance_of_mem_of_mem]
      grind [gluedField_covariance_of_notMem_of_notMem]) (Real.exp x)
  set S : ℝ → ℝ := fun ξ => Real.exp (x + γ * ξ - γ ^ 2 * C / 2) with hS
  set m₁ : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D₁).toReal with hm₁
  set m₂ : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D₂).toReal with hm₂
  have hm₁meas : Measurable m₁ := measurable_regularizedGMC_apply_toReal (P := P) (X := X) (Xc := Xc) (A := D₁) hX hXc hD₁ γ r
  have hm₂meas : Measurable m₂ := measurable_regularizedGMC_apply_toReal (P := P) (X := X) (Xc := Xc) (A := D₂) hX hXc hD₂ γ r
  have hSmeas : Measurable S := by
    fun_prop
  have hrestr₁ : νM.restrict D₁ = gmcReferenceMeasure.restrict D₁ := by
    simp_all [Set.inter_eq_left.mpr Set.subset_union_left]
  have hrestr₂ : νM.restrict D₁ᶜ = gmcReferenceMeasure.restrict D₂ := by
    rw [hνM, Measure.restrict_restrict hD₁.compl]
    congr 1
    ext z
    grind [invSub_disjoint.symm]
  have hfinY : ∀ᵐ q ∂PY, IsFiniteMeasure (regularizedGMC P Xc γ r q.1) ∧
      IsFiniteMeasure (regularizedGMC P Xc γ r q.2.1) := by
    filter_upwards [((Measure.quasiMeasurePreserving_fst).ae hfin), ((Measure.quasiMeasurePreserving_snd).ae ((Measure.quasiMeasurePreserving_fst).ae hfin))] with q hq1 hq2
    grind
  have hRightPoint : ∀ᵐ q ∂PY,
      ENNReal.ofReal (Real.exp (-(Real.exp x) *
        (fieldChaosMass PY (gluedField Φ D₁) (ν : Measure ℂ) (fun _ => 1) γ q).toReal)) =
      ENNReal.ofReal (Real.exp (-S q.2.2 * m₁ q.1) * Real.exp (-S q.2.2 * m₂ q.2.1)) := by
    filter_upwards [hfinY] with q ⟨hq1, hq2⟩
    congr 1
    change Real.exp (_ *
      (fieldChaosMass PY _ νM _ γ q).toReal) = _
    rw [gluedField_fieldChaosMass (P := P) (Φ := Φ) (γ := γ) νM hΦ D₁ C _ hD₁ q, hrestr₁, hrestr₂,
      ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r D₁ hD₁,
      ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r D₂ hD₂,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Real.exp_add]
    congr 1
    rw [hS, hm₁, hm₂]
    simp only
    rw [show x + γ * q.2.2 - γ ^ 2 * (C : ℝ) / 2 = x + (γ * q.2.2 - γ ^ 2 / 2 * C) by ring,
      Real.exp_add]
    ring
  rw [show (∫⁻ ω, ENNReal.ofReal _ ∂P) =
      ENNReal.ofReal (cutoffLaplace P Xc γ r U x) by
      rw [cutoffLaplace, ofReal_integral_eq_lintegral_ofReal
        (integrable_cutoffLaplace_integrand (P := P) (X := X) (Xc := Xc) (A := U) hX hXc (Real.exp_pos x).le hU γ r)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      apply lintegral_congr
      intro ω
      rw [regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r U hU ω]
      rfl, show (∫⁻ q, ENNReal.ofReal _ ∂PY) =
      ENNReal.ofReal (∫ ξ, cutoffLaplace P Xc γ r D₁ (x + γ * ξ - γ ^ 2 * C / 2) *
        cutoffLaplace P Xc γ r D₂ (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C) by
      rw [lintegral_congr_ae hRightPoint]
      have hSnn : ∀ ξ, 0 ≤ S ξ := fun ξ => (Real.exp_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal (by
          refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
          · rw [norm_mul]
            exact (mul_le_mul (laplaceProduct_integrand_bound (hSnn _) ENNReal.toReal_nonneg)
                    (laplaceProduct_integrand_bound (hSnn _) ENNReal.toReal_nonneg)
                    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (Eventually.of_forall fun _ => mul_nonneg (by positivity) (by positivity)),
        show ∫ q, Real.exp (-S q.2.2 * m₁ q.1) * Real.exp (-S q.2.2 * m₂ q.2.1) ∂P.prod (P.prod ((gaussianReal 0 C) : Measure ℝ)) = ∫ ξ, (∫ ω, Real.exp (-S ξ * m₁ ω) ∂P) * (∫ ω, Real.exp (-S ξ * m₂ ω) ∂P) ∂((gaussianReal 0 C) : Measure ℝ) by
          have hf₂ : Measurable  fun p : Ω × ℝ => Real.exp (-S p.2 * m₂ p.1)  := by
            fun_prop
          have hb₁ : ∀ p : Ω × ℝ, ‖Real.exp (-S p.2 * m₁ p.1)‖ ≤ 1 :=
            fun p => laplaceProduct_integrand_bound (hSnn _) (by positivity)
          have hb₂ : ∀ p : Ω × ℝ, ‖Real.exp (-S p.2 * m₂ p.1)‖ ≤ 1 :=
            fun p => laplaceProduct_integrand_bound (hSnn _) (by positivity)
          rw [integral_prod _ (by
              refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
              · fun_prop
              · rw [norm_mul]
                exact (mul_le_mul (hb₁ (q.1, q.2.2)) (hb₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))]
          -- inner Fubini step over `(q.2.1, q.2.2)`, swapping to integrate `q.2.1` first
          simp_rw [show ∀ ω₁ : Ω,  ∫ p , Real.exp (-S p.2 * m₁ ω₁) * Real.exp _
              ∂P.prod ((gaussianReal 0 C) : Measure ℝ)  = ∫ ξ, Real.exp _ * ∫ ω, Real.exp _ ∂P ∂((gaussianReal 0 C) : Measure ℝ) by
              intro ω₁
              rw [integral_prod_symm _ (by
                  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
                  · fun_prop
                  · rw [norm_mul]
                    exact (mul_le_mul (hb₁ (ω₁, p.2)) (hb₂ p) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))]
              apply integral_congr_ae
              filter_upwards [] with ξ
              exact integral_const_mul _ _]
          -- swap the remaining two integrals
          have hH : Integrable (fun p : Ω × ℝ =>
              Real.exp (-S p.2 * m₁ p.1) * ∫ ω, Real.exp (-S p.2 * m₂ ω) ∂P) (P.prod ((gaussianReal 0 C) : Measure ℝ)) := by
            refine Integrable.of_bound (C := 1) ((show Measurable _ by fun_prop).mul ((show Measurable  fun ξ : ℝ => ∫ ω, Real.exp (-S ξ * m₂ ω) ∂P  by
                have := hf₂.stronglyMeasurable.integral_prod_left' (μ := P)
                exact this.measurable).comp measurable_snd)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
            · rw [norm_mul]
              have hint : ‖∫ ω, Real.exp (-S p.2 * m₂ ω) ∂P‖ ≤ 1 := (norm_integral_le_of_norm_le (integrable_const 1)
                                                                      (Filter.Eventually.of_forall fun ω => hb₂ (ω, p.2))).trans_eq (by simp)
              bound
          rw [integral_integral_swap hH]
          apply integral_congr_ae
          filter_upwards [] with ξ
          exact integral_mul_const _ _]
      rfl] at hK
  exact (show cutoffLaplace P Xc γ r D x ≤ cutoffLaplace P Xc γ r U x by
      unfold cutoffLaplace
      refine integral_mono_ae (integrable_cutoffLaplace_integrand (P := P) (X := X) (Xc := Xc) (A := D) hX hXc (by positivity) Metric.isOpen_ball.measurableSet γ r) (integrable_cutoffLaplace_integrand (P := P) (X := X) (Xc := Xc) (A := U) hX hXc (by positivity) hU γ r) ?_
      filter_upwards [hfin] with ω hω
      apply Real.exp_le_exp.mpr
      have hmono : (regularizedGMC P Xc γ r ω U).toReal ≤ (regularizedGMC P Xc γ r ω D).toReal :=
        ENNReal.toReal_mono (by simp) (measure_mono (by
          intro z hz
          rw [hDdef, Metric.mem_ball, dist_zero_right]
          rcases hz with hz | hz
          · exact norm_lt_of_mem_invSub norm_invSubCenterLeft hz
          · exact norm_lt_of_mem_invSub norm_invSubCenterRight hz))
      nlinarith [Real.exp_pos x]).trans ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ => mul_nonneg (cutoffLaplace_nonneg P Xc γ r D₁ _)
                                                       (cutoffLaplace_nonneg P Xc γ r D₂ _))).mp hK)

include hX hXc

/-- Every inverse moment of the cutoff mass of the reference disk is bounded uniformly in the
cutoff. -/
theorem regularizedGMC_reference_inverse_moment_uniform (hγ : 0 < γ) (hγ2 : γ < 2) (hq : 0 < q) :
    ∃ K , ∀ r , 0 ≤ r →
      ∫⁻ ω,  regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))  ^ (-q) ∂P ≤ ENNReal.ofReal K :=
  by
  let _  := hX.1
  set D : Set ℂ := Metric.ball _ _ with hD
  have hDmeas : MeasurableSet D := Metric.isOpen_ball.measurableSet
  -- a-priori bound below one
  obtain ⟨π₀, hπ₀, hPZ⟩ := cutoffLaplace_apriori (R := 1 / 8) Xc γ hX hXc hγ hγ2 (by norm_num) (by norm_num)
  set π : ℝ := min π₀ 1 with hπdef
  have hπ : 0 < π := lt_min hπ₀ one_pos
  set h₀ : ℝ := (1 / 2) * (gmcReferenceMeasure D).toReal with hh₀
  have hh₀pos : 0 < h₀ := by
    rw [hh₀]
    exact mul_pos (by norm_num) (ENNReal.toReal_pos (gmc_reference_ball_intensity_pos (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))))
  -- base bound at coarse cutoffs
  obtain ⟨A₂, c₂, hc₂, hbase⟩ := cutoffLaplace_le_gaussian_bounded_cutoff P hX hXc γ hγ (1 / 8) (Real.log 4 + 1) (by norm_num) (by norm_num) (by positivity)
  -- recursion for the supremum
  set ε : ℝ := π / 4 with hε
  obtain ⟨A, c, hA, hc, hrec⟩ := cutoffLaplaceSup_recursion Xc γ ε hX hγ hXc invSepConst (by
      rw [← NNReal.coe_pos]
      change 0 < Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8))
      positivity) (fun r hr => cutoffLaplace_twoBranch P X hX Xc hXc γ r (by grind [Real.log_nonneg])) (by positivity) hc₂ hbase
  set G : ℝ → ℝ := cutoffLaplaceSup P Xc γ D with hG
  set c₀ : ℝ := -(2 * Real.log _ + γ ^ 2 / 2 * Real.log _ - γ ^ 2 * invSepConst / 2) with hc₀
  have hGanti : Antitone (cutoffLaplaceSup P Xc γ D) := by
      intro x y hxy
      refine cutoffLaplaceSup_le_of_forall Xc γ D fun r hr => ?_
      exact (cutoffLaplace_antitone hX hXc hDmeas γ r hxy).trans
        (le_cutoffLaplaceSup Xc γ D r hX hr x)
  have hG0 : ∀ x, 0 ≤ G x := (fun x => (cutoffLaplace_nonneg P Xc γ 0 D x).trans
                                (le_cutoffLaplaceSup Xc γ D 0 hX le_rfl x))
  have hrec'  :=
    hrec
  -- G tends to zero
  have hdecay : Tendsto (fun x  => A * Real.exp (-c * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x  => -c * x ^ 2) atTop atBot := by
      have := (tendsto_pow_atTop  two_ne_zero).const_mul_atTop hc
      simp_all
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul A
  have hsmall : ∀ᶠ x in atTop, G x ≤ 1 - π / 2 := by
    have hlim : Tendsto (fun x  => Real.exp (-(Real.exp x) * h₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x  => -(Real.exp x) * h₀) atTop atBot := by
        have := Real.tendsto_exp_atTop.atTop_mul_const hh₀pos
        exact (tendsto_neg_atTop_atBot.comp this).congr fun x => by simp
      exact Real.tendsto_exp_atBot.comp h1
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < π / 2))] with x hx
    refine cutoffLaplaceSup_le_of_forall Xc γ D fun r hr => ?_
    grind
  have hGlim : Tendsto G atTop (𝓝 0) := by
      have hbdd : BddBelow (Set.range G) := ⟨0, by rintro _ ⟨x, rfl⟩; grind⟩
      have htend  := tendsto_atTop_ciInf hGanti hbdd
      set g : ℝ := ⨅ x, G x
      have hg0  := le_ciInf hG0
      have hgL : g ≤ ((1 - π / 2) : ℝ) := by
        obtain ⟨x, hx⟩ := hsmall.exists
        exact (ciInf_le hbdd x).trans hx
      have hineq  :=
        le_of_tendsto_of_tendsto htend (hdecay.add (((htend.comp (by
                                       exact tendsto_atTop_add_const_right atTop (-c₀) (tendsto_id.const_mul_atTop (by norm_num)))).pow 2).const_mul ((1 + ε) : ℝ))) (eventually_atTop.2 ⟨(0 : ℝ), fun x => hrec' x⟩)
      have hBg : ((1 + ε) : ℝ) * g < 1 := by
        nlinarith
      have hg_nonpos : g ≤ 0 := by
        nlinarith
      grind
  -- stretched-exponential decay
  obtain ⟨C', d, β, hd, hβ, hstretch⟩ := quadRec_stretched_exp hGanti hG0 c hc hGlim (by norm_num) (by norm_num) hA (by linarith) hrec'
  -- tail of the cutoff mass
  obtain ⟨K, hK⟩ := lintegral_rpow_neg_le_of_stretched_tail (Real.exp 1 * C') hd hβ hq
  refine ⟨K, fun r hr => ?_⟩
  apply hK P (fun ω => regularizedGMC P Xc γ r ω D) ((Measure.measurable_coe hDmeas).comp (regularizedGMC_measurable γ r hX hXc)).aemeasurable
  intro x hx
  exact ((measure_mono fun ω => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le).trans (measure_toReal_le_le_exp_mul_laplace (P := P) (measurable_regularizedGMC_apply_toReal hX hXc hDmeas γ r) (fun _ => ENNReal.toReal_nonneg) x)).trans (by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact (le_cutoffLaplaceSup Xc γ D r hX hr x).trans (hstretch x hx))

end DOZZ.Proofs
