module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.FourPoint.FourPointT
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.FieldChaosConstantTrick
public import Mathlib.Analysis.Complex.Tietze
public import DOZZ.GFFStructure.CircleCovariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- Every finite family of circle averages of an equator GFF is centered jointly Gaussian. -/
theorem circleAverage_finite_family_jointly_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (p : ι → ℂ × ℝ) :
    IsCenteredJointlyGaussian P  fun ω i => Xc ω (p i).1 (p i).2  := by
  obtain ⟨hProcess, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  refine ⟨hX.1, ?_, ?_⟩
  · intro i
    exact hProcess.aemeasurable _
  · intro a
    let S (ω : Ω) := ∑ i, a i * Xc ω (p i).1 (p i).2
    have hLaw : HasGaussianLaw S P := by
      exact (show IsGaussianProcess
            _ P by
              simpa only [smul_eq_mul] using (show IsGaussianProcess
                  (fun i => fun ω => Xc ω (p i).1 (p i).2) P by simpa only [Function.comp_def] using hProcess.comp_right p).smul a).hasGaussianLaw_fun_sum 
    have hMeanS : (∫ ω, S ω ∂P) = 0 := by
      rw [integral_finsetSum]
      · simp [integral_const_mul, hMean]
      · intro i hi
        exact (hProcess.hasGaussianLaw_eval _).integrable.const_mul _
    grind [hLaw.memLp_two, hLaw.map_eq_gaussianReal]

variable {N : ℕ} (f : ℂ → ℝ) {Ω ι : Type*} {a : ℝ} [MeasurableSpace Ω] {A y : ℝ} (s : Finset ι)
  {L b : ℝ} {P : Measure Ω} (α : Fin N → ℝ) {X : Ω → Distr} (γ : ℝ) {dens : ℂ → ℝ} {ε t ε₀ : ℝ}
  {Y : Ω → ℝ → ℂ → ℝ} {δ : ℝ} (z : Fin N → ℂ) (hX : IsEquatorGFF P X) (hε : 0 < ε)
  (Z : Ω → ℝ → ℂ → ℝ) {U : Set ℂ} (hL : 1 ≤ L) {Rr : ℝ} (hδ : 0 < δ) {Xc : Ω → ℂ → ℝ → ℝ}
  (hy1 : L⁻¹ ≤ y) (αinf : ℝ) (x : ℂ) (hδ1 : δ ≤ 1)
  (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hXc : IsCircleAverage P X Xc) (hRr : 1 ≤ Rr)
  (ha1 : 1 ≤ a) (hy2 : y ≤ L) (r : ℝ) (hb : 0 < b) (hz : ∀ j, 2 * ‖z j‖ ≤ Rr) (haA : a ≤ A)
  (e : ℝ) (hAL : A ≤ L * δ) (hx : Rr < ‖x‖)

include hX hXc in
/-- At every finite circle cutoff, the expected chaos mass of a measurable set equals its
reference mass. The proof is pointwise Gaussian Wick normalization followed by Tonelli. -/
theorem regularizedGMC_lintegral_eq_reference {A : Set ℂ} (hA : MeasurableSet A) :
    ∫⁻ ω, regularizedGMC P Xc γ r ω A ∂P = gmcReferenceMeasure A := by
  classical
  let  := hX.1
  let V (x : ℂ) := ∫ ω, Xc ω x r ^ 2 ∂P
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) *
      normPlus p.2 ^ (-4 : ℝ))
  let G (p : Ω × ℂ) := if p.2 ∈ A then density p else 0
  have hVmeas : Measurable V := by
    change Measurable fun x => ∫ ω, (fun x ω => Xc ω x r ^ 2) x ω ∂P
    exact (show Measurable _ by
        have hbase  :=
          (hXc.1 r).comp measurable_swap
        change Measurable fun p : ℂ × Ω => _ ^ 2
        rw [show (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
            fun p => Xc p.2 p.1 r * Xc p.2 p.1 r by grind]
        exact hbase.mul hbase).stronglyMeasurable.integral_prod_right.measurable
  have hfield  := hXc.1 r
  have hnormProduct : Measurable  fun p : Ω × ℂ => normPlus p.2  :=
    (show Measurable  fun x : ℂ => normPlus x  by
      unfold normPlus
      fun_prop).comp measurable_snd
  have hG : Measurable G := Measurable.ite (hA.preimage measurable_snd) (by fun_prop) measurable_const
  have hV x : gaussianVariance P (fun ω => Xc ω x r) = V x := by
    grind [gaussianVariance, gaussianCovariance]
  have hwick x :
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (γ * Xc ω x r - γ ^ 2 / 2 * V x)) ∂P = 1 := by
    let p : Fin 1 → ℂ × ℝ := fun _ => (x, r)
    let Z : Ω → Fin 1 → ℝ := fun ω i => Xc ω (p i).1 (p i).2
    simpa [Z, p, hV x] using  wick_exponential_lintegral_expectation (P := P) (Z := Z) (by apply circleAverage_finite_family_jointly_gaussian <;> assumption) 0 γ 
  have hsection ω :
      ∫⁻ x in A, density (ω, x) ∂volume = ∫⁻ x, G (ω, x) ∂volume := by
    rw [← lintegral_indicator hA]
    rfl
  have hdensityIntegral x :
      ∫⁻ ω, density (ω, x) ∂P = ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) := by
    change ∫⁻ ω, ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - _ * V x) * normPlus x ^ _) ∂P = _
    exact Eq.trans (by
            apply lintegral_congr
            intro ω
            exact ENNReal.ofReal_mul (Real.exp_nonneg _)) ((lintegral_mul_const'' _ (by fun_prop)).trans (by simp_all))
  calc
    _ =
        ∫⁻ ω, ∫⁻ x, G (ω, x) ∂volume ∂P := by
          apply lintegral_congr
          intro ω
          rw [regularizedGMC, withDensity_apply _ hA]
          exact hsection ω
    _ = ∫⁻ x, ∫⁻ ω, G (ω, x) ∂P ∂volume := by
          rw [← lintegral_prod G hG.aemeasurable,
            lintegral_prod_symm G hG.aemeasurable]
    _ = ∫⁻ x in A, ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) ∂volume := by
          rw [← lintegral_indicator hA]
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ A
          · simp [G, hx, hdensityIntegral]
          simp [G, hx]
    _ = _ := by
          grind [gmcReferenceMeasure, withDensity_apply]

include hb in
/-- Beyond one natural scale, all linear error conditions for a fixed two-root barrier hold and
the coarse radius is below the admissible cutoff. -/
theorem exists_natural_scale_after_covariance_errors (C : ℝ) {η cutoff : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hη : 0 < η) (hcutoff : 0 < cutoff) :
    ∃ k₀ : ℕ, Real.exp (-k₀) ≤ cutoff ∧
      C < k₀ ∧ C ≤ η * k₀ ∧
        2 * γ * C + 1 ≤ η * b * k₀ := by
  let T₂  := max (C + 1) (C / η + 1)
  let T₃  := max ((2 * γ * C + 1) / (η * b) + 1) (max 0 (Real.log (1 / cutoff)))
  let T  := max T₂ T₃
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt T
  have hT₂ : T₂ ≤ T := le_max_left ..
  have hT₃ : T₃ ≤ T := le_max_right ..
  have hCplus  := le_trans (le_max_left ..) hT₂
  have hCrate  := le_trans (le_max_right ..) hT₂
  have hoffset  :=
    le_trans (le_max_left ..) hT₃
  have hlog  :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) hT₃)
  have hkCrate : C / η < k₀ := by linarith
  have hkoffset : (2 * γ * C + 1) / (η * b) < k₀ := by linarith
  refine ⟨k₀, by
      by_cases hcutoff1 : cutoff < 1
      · have hexp : Real.exp (-Real.log (1 / cutoff)) = cutoff := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
        exact le_of_lt <| (Real.exp_lt_exp.mpr (by linarith)).trans_eq hexp
      · exact (Real.exp_le_one_iff.mpr
          (by linarith)).trans (le_of_not_gt hcutoff1), by linarith, ?_, ?_⟩
  · have hmul  := mul_lt_mul_of_pos_left hkCrate hη
    have hcancel : η * (C / η) = C := by field_simp
    linarith
  · have hmul := mul_lt_mul_of_pos_left hkoffset (mul_pos hη hb)
    have hcancel :  η * b  * ((2 * γ * C + 1) / (η * b)) = 2 * γ * C + 1 := by
      field_simp
    linarith

include hY in
/-- A planar Riesz kernel with exponent below two is integrable against the product of the
reference measure restricted to a compact chart piece. The continuous reference density is bounded
on that compact set, so the product reference measure is dominated by a constant multiple of
restricted planar volume. -/
theorem admissible_logRegularization_reference_pair_kernel_lintegrable {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {κ : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) :
    ∫⁻ p ,
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂
        ((logRegularizationReference U dens).restrict K).prod
          ((logRegularizationReference U dens).restrict K) ≠ ∞ := by
  let ν  := (logRegularizationReference U dens).restrict K
  let volK  := volume.restrict K
  let c  := ENNReal.ofReal
      (max  (hK.bddAbove_image (hY.densityContinuous.mono hKU)).choose  0)
  have hν : ν = volK.withDensity  fun x => ENNReal.ofReal (dens x)  := by
    simp [ν, volK, logRegularizationReference, restrict_withDensity hK.measurableSet, Measure.restrict_restrict_of_subset hKU]
  have hdenBound : ∀ x ∈ K, ENNReal.ofReal (dens x) ≤ c := by
    intro x hx
    dsimp [c]
    have hle : dens x ≤ max
         (hK.bddAbove_image (hY.densityContinuous.mono hKU)).choose  0 := by
      exact le_trans ((hK.bddAbove_image (hY.densityContinuous.mono hKU)).choose_spec (Set.mem_image_of_mem dens hx)) (by simp)
    gcongr
  have hνle : ν ≤ c • volK := by
    rw [hν, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    grind
  obtain ⟨B, hB, hpair⟩ :=
     show ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∫⁻ p in K ×ˢ K, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂ volume.prod volume  ≤ C by
      obtain ⟨C, hC, huniform⟩ :=
         show ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u ∈ K, ∫⁻ z in K, ENNReal.ofReal (‖z - u‖ ^ (-κ)) ∂volume ≤ C by
          obtain ⟨R₁, hR₁, hLnorm⟩ := hK.isBounded.exists_pos_norm_lt
          obtain ⟨R₂, hR₂, hKnorm⟩ := hK.isBounded.exists_pos_norm_lt
          let R  := R₁ + R₂
          let B : Set ℂ := Metric.closedBall 0 R
          let f (z : ℂ) := ENNReal.ofReal (‖z‖ ^ (-κ))
          let C  := ∫⁻ z in B, f z ∂volume
          refine ⟨C, by
              dsimp [C, f]
              rw [← ofReal_integral_eq_lintegral_ofReal ((show LocallyIntegrable (fun z : ℂ => ‖z‖ ^ (-κ)) volume by
                  refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (E := ℂ) (F := ℝ)
                    (μ := volume) (C := 1) (α := κ) ?_ ?_ ?_ ?_
                  · simp
                  · simp_all
                  · filter_upwards [] with z
                    exact (abs_of_nonneg (by positivity)).trans_le (by simp)
                  · have hα0  := hκ.le
                    rw [show (fun z : ℂ => ‖z‖ ^ (-κ)) =
                        fun z => (‖z‖ ^ κ)⁻¹ by
                        grind [Real.rpow_neg]]
                    fun_prop).integrableOn_isCompact (isCompact_closedBall ..)) (ae_of_all _  fun z => Real.rpow_nonneg (norm_nonneg _) _ )]
              simp, ?_⟩
          intro u hu
          let e (z : ℂ) := z + u
          have he  :=
            MeasureTheory.measurePreserving_add_right volume u
          have hsubset z (hz : z ∈ e ⁻¹' K) : z ∈ B := by
            simpa [B] using  by
                rw [show ‖z‖ = ‖ z + u  - u‖ by simp]
                apply le_of_lt
                exact (norm_sub_le _ _).trans_lt (add_lt_add (hLnorm _ hz) (hKnorm u hu)) 
          exact ((show ∫⁻ z in K, ENNReal.ofReal _ ∂volume =
                ∫⁻ z in e ⁻¹' K, f z ∂volume by
              calc
                _ = ∫⁻ z in K, ENNReal.ofReal _ ∂volume.map e := by
                      rw [he.map_eq]
                _ = ∫⁻ z in e ⁻¹' K,
                      ENNReal.ofReal _ ∂volume := by
                        rw [setLIntegral_map hK.measurableSet (by fun_prop) he.measurable]
                _ = _ := by
                      simp [f]).trans_le (lintegral_mono_set hsubset)).trans_eq rfl 
      let f (p : ℂ × ℂ) := ENNReal.ofReal  (‖p.1 - p.2‖ ^ κ)⁻¹ 
      have hpair :
          ∫⁻ p in _, _ ∂ volume.prod volume  =
            ∫⁻ x in K, ∫⁻ y in K, _ ∂volume ∂volume :=
        setLIntegral_prod f (by fun_prop)
      have hinner x (hx : x ∈ K) :
          ∫⁻ y in K, f (x, y) ∂volume ≤ C := by
        grind [Real.rpow_neg, norm_sub_rev]
      have houter :
          ∫⁻ x in K, _ ∂volume ≤ C * volume K := (setLIntegral_mono measurable_const fun x => hinner x).trans_eq (by simp)
      have hkernel : (fun p  => ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ))) = f := by
        grind [Real.rpow_neg]
      refine ⟨C * volume K, ENNReal.mul_ne_top hC hK.measure_ne_top, ?_⟩
      grind 
  have hlin :
      _  ≤
      ∫⁻ p ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂ (c * c) •  volK.prod volK   :=
    lintegral_mono' ((@Measure.prod_mono ℂ ℂ _ _ ν _ ν _
                       (by
                   rw [hν]
                   infer_instance) (by infer_instance) hνle hνle).trans_eq (by
                       simp [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]))  fun _ => le_rfl 
  have hlin' :
      ∫⁻ p ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂ (c * c) •  volK.prod volK   =
      c * c * ∫⁻ p ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂ volK.prod volK  := by
    simp
  have hbaseLeB :
       ∫⁻ p ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂ volK.prod volK   ≤ B := by
    grind [Measure.prod_restrict]
  grind [ENNReal.mul_ne_top, ENNReal.ofReal_ne_top]

/-- Wick-pair tilting with a finite family of coarse rectangle constraints left visible. The
coarse coordinates may be any selected coordinates of the jointly Gaussian family; this is the
finite-barrier identity used to compare mixed cutoffs. -/
theorem finite_gaussian_wick_pair_tilt_with_coarse_rectangle
    {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Measure Ω) (V : Ω → ι → ℝ)
    (hV : IsCenteredJointlyGaussian P V) (p q : ι) (γ : ℝ)
    (e : κ → ι) (barrier : κ → ℝ) :
    let F : (ι → ℝ) → ℝ≥0∞ := fun z =>
      Set.indicator {z | ∀ i, z (e i) ≤ barrier i}
        (fun _ => 1) z
    ∫⁻ ω,
      ENNReal.ofReal (Real.exp (γ * V ω p - γ ^ 2 / 2 *
        gaussianVariance P (fun ω => V ω p))) *
      ENNReal.ofReal (Real.exp (γ * V ω q - γ ^ 2 / 2 *
        gaussianVariance P (fun ω => V ω q))) *
      F (V ω) ∂P =
    ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
      (gaussianCovariance P (fun ω => V ω p) (fun ω => V ω q) +
        gaussianCovariance P (fun ω => V ω q) (fun ω => V ω p)))) *
      (∫⁻ ω, F (fun i => V ω i + γ *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω p) + γ *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω q)) ∂P) := by
  classical
  have hset : MeasurableSet {z : ι → ℝ | ∀ i : κ, z (e i) ≤ barrier i} := by
    measurability
  exact finite_gaussian_wick_pair_tilt γ hV p q (by fun_prop)

/-- Every finite Gaussian rectangle indicator has expectation between zero and one. -/
theorem integral_gaussianRectangleIndicator_abs_le_one [Fintype ι] (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z) (barrier : ι → ℝ) {shift : ι → ℝ} :
    |∫ ω, gaussianRectangleIndicator Z barrier shift ω ∂P| ≤ 1 := by
  classical
  have hbound : ∀ᵐ ω ∂P, ‖gaussianRectangleIndicator Z barrier shift ω‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    dsimp [gaussianRectangleIndicator]
    grind
  have hPfinite : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [hZ.1.measure_univ]
    simp
  have hone : Integrable (fun _  => (1 : ℝ)) P := by
    fun_prop
  exact (norm_integral_le_integral_norm 
_).trans ((integral_mono_ae (hone.mono' (by
                                                                          rw [show gaussianRectangleIndicator Z barrier shift = (fun z => if z ∈  {z | ∀ i, z i + shift i ≤ barrier i}  then 1 else 0) ∘ Z by rfl]
                                                                          exact ((Measurable.ite (by measurability) measurable_const measurable_const).comp_aemeasurable (by
                                                                              apply AEMeasurable.of_eval
                                                                              intro i
                                                                              exact hZ.2.1 i)).aestronglyMeasurable) hbound).norm hone hbound).trans_eq (by
                                                       simp [Measure.real_def, hZ.1.measure_univ]))

/-- Uniform convergence of the Wick prefactor and the finite-barrier probability implies uniform
convergence of their mixed two-point product. The probability factors are bounded by one; only
the limiting Wick prefactor needs a uniform bound. -/
theorem tendsto_uniformlyOn_product_of_tendsto_uniformlyOn
    {α : Type*} (S : Set α) (M : ℝ) (hM : 0 ≤ M)
    (F F₀ G G₀ : ℝ → ℝ → α → ℝ)
    (hF : ∀ δ , 0 < δ → ∃ ε₀ , 0 < ε₀ ∧ ∀ ε ε' ,
      0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ∀ p ∈ S,
        |F ε ε' p - F₀ 0 0 p| < δ)
    (hGcloseFam : ∀ δ , 0 < δ → ∃ ε₀ , 0 < ε₀ ∧ ∀ ε ε' ,
      0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ∀ p ∈ S,
        |G ε ε' p - G₀ 0 0 p| < δ)
    (hF₀ : ∀ p ∈ S, |F₀ 0 0 p| ≤ M)
    (hG₀ : ∀ p ∈ S, |G₀ 0 0 p| ≤ 1)
    :
    ∀ η' , 0 < η' → ∃ ε₀ , 0 < ε₀ ∧ ∀ ε ε' ,
      0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ∀ p ∈ S,
        |F ε ε' p * G ε ε' p - F₀ 0 0 p * G₀ 0 0 p| < η' := by
  intro η' hη'
  let δ  := min 1 (η' / (4 * (M + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδone : δ ≤ 1 := min_le_left ..
  have hδsmall : δ ≤ _ := min_le_right ..
  obtain ⟨εF, hεF, hFclose⟩ := hF δ hδ
  obtain ⟨εG, hεG, hGclose⟩ := hGcloseFam δ hδ
  refine ⟨min εF εG, by positivity, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut p hp
  have hFc  :=
    hFclose ε ε' hε (le_trans hεcut (by simp)) hε'
      (le_trans hε'cut (by simp)) p hp
  have hprod :
      |F ε ε' p * G ε ε' p - F₀ 0 0 p * G₀ 0 0 p| ≤
        (M + δ) * δ + δ := by
    calc
      _ = |F ε ε' p * (G ε ε' p - G₀ 0 0 p) +
            (F ε ε' p - F₀ 0 0 p) * G₀ 0 0 p| := by
              ring_nf
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul (by
              calc
                _ ≤ _ := Eq.trans_le (by simp) ((abs_add_le _ _).trans (add_le_add hFc.le (hF₀ p hp)))
                _ = M + δ := by ring) (hGclose ε ε' hε (le_trans hεcut (by simp)) hε'
                                        (le_trans hε'cut (by simp)) p hp).le (abs_nonneg _) (by positivity)
        · exact (mul_le_mul hFc.le (hG₀ p hp) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsmall : (M + δ) * δ + δ < η' := by
    have hδsmall' : δ ≤ η' / 4 := hδsmall.trans (by
                                    apply (div_le_div_iff₀ (by positivity)
                                      (by positivity)).2
                                    nlinarith)
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [ by
        calc
          M * δ ≤ η' * (M / (4 * (M + 1))) := (mul_le_mul_of_nonneg_left hδsmall hM).trans_eq (by ring)
          _ ≤ η' * (1 / 4) := by
            apply mul_le_mul_of_nonneg_left _ hη'.le
            apply (div_le_div_iff₀ (by positivity)
              (by positivity)).2
            nlinarith
          _ = η' / 4 := by ring ]
  linarith

/-- One regularized Gaussian Wick weight, in nonnegative form for Tonelli arguments. -/
def admissibleLogWickWeight
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (γ ε : ℝ) (x : ℂ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (γ * Y ω ε x - γ ^ 2 / 2 * gaussianVariance P (fun ω' => Y ω' ε x)))

/-- Mixed two-root Wick kernel with the growing barrier imposed at each root. -/
def compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (Y Z : Ω → ℝ → ℂ → ℝ) (γ a : ℝ) (k₀ : ℕ)
    (r s : ℝ) (x y : ℂ) (b₁ b₂ : Bool) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω,
    admissibleLogWickWeight P (if b₁ then Y else Z) γ (Real.exp (-r)) x ω *
    admissibleLogWickWeight P (if b₂ then Y else Z) γ (Real.exp (-s)) y ω *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)
      (fun _ => (1 : ℝ≥0∞)) (ω, x) *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ s)
      (fun _ => (1 : ℝ≥0∞)) (ω, y) ∂P

/-- The mixed Wick kernel with both growing barriers truncated at the fixed integer level `m`.
This is the finite-dimensional approximation used on separated spatial slices. -/
def compatibleAdmissibleSelectedFiniteBarrierPairKernel
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y Z : Ω → ℝ → ℂ → ℝ) (γ a : ℝ) (k₀ m : ℕ)
    (ε δ : ℝ) (x y : ℂ) (b₁ b₂ : Bool) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω,
    admissibleLogWickWeight P (if b₁ then Y else Z) γ ε x ω *
    admissibleLogWickWeight P (if b₂ then Y else Z) γ δ y ω *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
      (fun _ => (1 : ℝ≥0∞)) (ω, x) *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
      (fun _ => (1 : ℝ≥0∞)) (ω, y) ∂P

/-- Once both cutoffs include every scale through `m`, the full growing-barrier kernel is
dominated by its finite-barrier truncation. -/
theorem compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_le_finiteBarrier (k₀ : ℕ) {m : ℕ} {s : ℝ} (y : ℂ) (b₁ b₂ : Bool) (hmr : m ≤ r) (hms : m ≤ s) :
    compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Z γ a k₀ r s x y b₁ b₂ ≤
      compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Z γ a k₀ m
        (Real.exp (-r)) (Real.exp (-s)) x y b₁ b₂ := by
  classical
  have hsubset (t : ℝ) (hmt : m ≤ t) (ω : Ω) (z : ℂ) :
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ t)
          (fun _ => (1 : ℝ≥0∞)) (ω, z) ≤
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => (1 : ℝ≥0∞)) (ω, z) := by
    by_cases hgood : (ω, z) ∈ admissibleGrowingBarrierSet Y a k₀ t
    · have hsmall : (ω, z) ∈ admissibleGrowingBarrierSet Y a k₀ m := by
        intro k hk₀ hkm
        bound
      simp_all
    simp_all
  apply lintegral_mono
  intro ω
  bound

include hY in
/-- A selected Wick weight is jointly measurable in the sample and spatial point at every
admissible cutoff. -/
theorem compatibleAdmissibleSelectedWickWeight_measurable [IsProbabilityMeasure P] {ε₁ : ℝ} (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z) (b : Bool) :
    Measurable  fun q : Ω × ℂ =>
      admissibleLogWickWeight P (if b then Y else Z) γ ε q.2 q.1  := by
  cases b with
  | false =>
      change Measurable fun q : Ω × ℂ => ENNReal.ofReal (Real.exp
       (γ * Z q.1 ε q.2 - _ / 2 *
         gaussianVariance P fun ω => Z ω ε q.2))
      have hvar : Measurable  fun q : Ω × ℂ => gaussianVariance P
          _  := (admissibleLogRegularization_variance_measurable P hZ ε).comp measurable_snd
      have hfield  :=
        hZ.measurableAtScale ε
      fun_prop
  | true =>
      change Measurable fun q : Ω × ℂ => ENNReal.ofReal (Real.exp
       (γ * Y q.1 ε q.2 - _ / 2 *
         gaussianVariance P fun ω => Y ω ε q.2))
      have hvar : Measurable  fun q : Ω × ℂ => gaussianVariance P
          _  := (admissibleLogRegularization_variance_measurable P hY ε).comp measurable_snd
      have hfield  :=
        hY.measurableAtScale ε
      fun_prop

include hX hXc in
/-- The second-moment covariance of two circle averages is their double-circle kernel energy. -/
theorem isCircleAverage_covariance (y : ℂ) (s : ℝ) :
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y s) =
      ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r := by
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  calc
    _ =
        ∫ ω, Xc ω x r * Xc ω y s ∂P := rfl
    _ = ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r := Eq.trans (by
          symm
          simp only [ProbabilityTheory.covariance]
          simp_all) ((circleAverage_covariance x y hX r hXc s).trans (show  ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r  =
        -circleLogPotential ‖x - y‖₊
            ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ +
          circleLogPotential ‖x‖₊
            ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ +
          circleLogPotential ‖y‖₊
            ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩ by
      rw [integral_integral_gffKernel_eq_logmax]
      grind [norm_sub_rev, integral_logmax_circleMeasure_eq_closed, integral_log_normPlus_circleMeasure_eq_closed]).symm)

theorem log_one_div_exp_neg_eq : Real.log (1 / Real.exp (-t)) = t := by
  simp

include hε

theorem exp_neg_log_one_div : Real.exp (-Real.log (1 / ε)) = ε := by
  simp [Real.exp_log hε]

theorem log_one_div_nonneg_of_le_one (hε1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hε]
  linarith

omit hε

theorem normPlus_pos : 0 < normPlus x :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

theorem continuous_normPlus : Continuous normPlus :=
  continuous_const.max continuous_norm

include hX hXc in
/-- Circle averages of an equator GFF are admissible on every open chart. -/
theorem isCircleAverage_admissible (hU : IsOpen U) :
    IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) 1
       fun ω ε x => Xc ω x (Real.log (1 / ε))  := by
  have hJG : ∀ (n : ℕ) (p : Fin n → ℂ × ℝ), IsCenteredJointlyGaussian P  fun ω i => Xc ω (p i).1 (p i).2  :=  fun n => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc 
  have hCov : ∀ x y r s, gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y s) = circleKernel x r y s :=  fun x y r s => by apply isCircleAverage_covariance <;> assumption 
  have hD1  := abs_circleKernel_sub_log_le
  have hD2  := abs_circleKernel_sub_gffKernel_le
  have hD3  := abs_circleKernel_sub_integral_gffKernel_le
  have hball : ∀ K : Set ℂ, IsCompact K → ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    intro K hK
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hK.isBounded
    refine ⟨max R 0, by positivity, fun x hx => ?_⟩
    have := hR hx
    simp_all
  have hC0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Real.log 3 + 2 * Real.log (1 + R) := by
    bound
  refine
    { measurableAtScale := fun ε => hXc.1 (Real.log (1 / ε))
      openChart := hU
      densityContinuous := ?_
      densityPositive := fun x _ => Real.rpow_pos_of_pos (normPlus_pos x) _
      cutoffPositive := one_pos
      gaussian := fun n q _ => hJG n fun i => ((q i).2, Real.log (1 / (q i).1))
      covarianceBound := ?_
      coarseVarianceBound := ?_
      coarseMixedBound := ?_
      offDiagonalLimit := ?_
      fixedCoarseLimit := ?_ }
  · -- density
    exact (continuous_normPlus.rpow_const
      fun x => Or.inl (normPlus_pos x).ne').continuousOn
  · -- mixed logarithmic covariance bound
    intro K hK _
    obtain ⟨R, hR0, hR⟩ := hball K hK
    refine ⟨Real.log 3 + 2 * Real.log (1 + R), hC0 R hR0, ?_⟩
    intro ε δ hε hε1 hδ hδ1 x hx y hy
    have h := hD1 R hR0 x y (hR x hx) (hR y hy) (Real.log (1 / ε)) (Real.log (1 / δ))
      (log_one_div_nonneg_of_le_one hε hε1) (log_one_div_nonneg_of_le_one hδ hδ1)
    grind [exp_neg_log_one_div]
  · -- coarse variance
    intro K hK _
    obtain ⟨R, hR0, hR⟩ := hball K hK
    refine ⟨Real.log 3 + 2 * Real.log (1 + R), hC0 R hR0, ?_⟩
    intro k _ x hx
    have h := hD1 R hR0 x x (hR x hx) (hR x hx) (k : ℝ) (k : ℝ)
      (Nat.cast_nonneg k) (Nat.cast_nonneg k)
    rw [sub_self, norm_zero, max_self,
      max_eq_right (by positivity), log_one_div_exp_neg_eq] at h
    simp only [log_one_div_exp_neg_eq]
    unfold gaussianVariance
    grind
  · -- same-centre mixed coarse covariance
    intro K hK _
    obtain ⟨R, hR0, hR⟩ := hball K hK
    refine ⟨Real.log 3 + 2 * Real.log (1 + R), hC0 R hR0, ?_⟩
    intro k _ ε hε hεk x hx
    have hε1 : ε ≤ 1 := hεk.trans (by linarith)
    have h := hD1 R hR0 x x (hR x hx) (hR x hx) (k : ℝ) (Real.log (1 / ε))
      (Nat.cast_nonneg k) (log_one_div_nonneg_of_le_one hε hε1)
    rw [exp_neg_log_one_div hε, sub_self, norm_zero, max_eq_left hεk,
      max_eq_right (by positivity), log_one_div_exp_neg_eq] at h
    simp only [log_one_div_exp_neg_eq]
    rwa [hCov]
  · -- separated off-diagonal limit with continuous regular part
    refine ⟨fun x y => Real.log (normPlus x) + Real.log (normPlus y), ?_, ?_⟩
    · have hc  :=
        continuous_normPlus.log fun x => (normPlus_pos x).ne'
      exact ((hc.comp continuous_fst).add (hc.comp continuous_snd)).continuousOn
    · intro K _ _ s hs η hη
      refine ⟨min (s / 2) (η / 3), by positivity, ?_⟩
      intro ε ε' hε hεδ hε' hε'δ x _ y _ hxy
      have hεs : ε ≤ s / 2 := hεδ.trans (by simp)
      have hε's : ε' ≤ s / 2 := hε'δ.trans (by simp)
      have hεη : ε ≤ η / 3 := hεδ.trans (by simp)
      have hε'η : ε' ≤ η / 3 := hε'δ.trans (by simp)
      have h := hD2 x y (Real.log (1 / ε)) (Real.log (1 / ε'))
        (by grind [exp_neg_log_one_div])
      rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε'] at h
      have hk : gffKernel x y =
          Real.log (1 / ‖x - y‖) + (Real.log (normPlus x) + Real.log (normPlus y)) := by
        unfold gffKernel
        grind [Real.log_inv]
      simp only [hCov]
      rw [← hk]
      linarith
  · -- fixed-coarse-scale limit
    refine ⟨fun k x y => ∫ v, gffKernel x v ∂circleMeasure y k, ?_⟩
    intro K _ _ k _ η hη
    have hpos : 0 < Real.exp k + 1 := by positivity
    refine ⟨η / (2 * (Real.exp k + 1)), by positivity, ?_⟩
    intro ε hε hεδ x _ y _
    have hεη : ε ≤ η / (2 * (Real.exp k + 1)) := hεδ.trans (by simp)
    have h := hD3 x y (Real.log (1 / ε)) (k : ℝ)
    rw [exp_neg_log_one_div hε] at h
    simp only [log_one_div_exp_neg_eq]
    rw [hCov]
    have hb : (Real.exp k + 1) * ε ≤ η / 2 := (mul_le_mul_of_nonneg_left hεη hpos.le).trans_eq (by field_simp)
    linarith

theorem referenceDensity_pos : 0 < normPlus x ^ (-4 : ℝ) :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _

/-- Lebesgue integration as integration against the compactifying reference measure. -/
theorem integral_volume_eq_integral_gmcReferenceMeasure :
     ∫ x, f x ∂volume  =
      ∫ x, (normPlus x ^ (-4 : ℝ))⁻¹ * f x ∂gmcReferenceMeasure := by
  rw [← show gmcReferenceMeasure.withDensity _ = volume by
      apply withDensity_inv_same refWeight_measurable
      · exact ae_of_all _ fun x =>
          (ENNReal.ofReal_pos.mpr (referenceDensity_pos x)).ne'
      · exact ae_of_all _ fun x => ENNReal.ofReal_ne_top]
  exact (integral_withDensity_eq_integral_toReal_smul
          (show Measurable  fun x => _⁻¹  from refWeight_measurable.inv) (ae_of_all _ fun x => ENNReal.inv_lt_top.mpr
                                                                                        (ENNReal.ofReal_pos.mpr (referenceDensity_pos x))) f).trans (by
          congr 1
          funext x
          simp only [refWeight, ENNReal.toReal_inv, ENNReal.toReal_ofReal
            (referenceDensity_pos x).le, smul_eq_mul])

/-- The planar kernel pairing written with reference-measure test weights. -/
theorem volume_gffKernel_pairing_eq_reference (g : ℂ → ℝ) :
     ∫ x, ∫ y, f x * gffKernel x y * g y ∂volume ∂volume  =
      ∫ x, ∫ y,  f x * (normPlus x ^ (-4 : ℝ))⁻¹  * gffKernel x y *
        (g y * (normPlus y ^ (-4 : ℝ))⁻¹) ∂gmcReferenceMeasure
        ∂gmcReferenceMeasure := by
  rw [integral_volume_eq_integral_gmcReferenceMeasure]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_volume_eq_integral_gmcReferenceMeasure, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

/-- The Jacobian-adjusted test, normalized by the reference density, is the inverted original
test normalized by that density. -/
theorem inversionTestFunction_reference_weight (hx : x ≠ 0) :
    inversionTestFunction f x * (normPlus x ^ (-4 : ℝ))⁻¹ =
      f x⁻¹ * (normPlus x⁻¹ ^ (-4 : ℝ))⁻¹ := by
  have hJ : (‖x‖ ^ 2)⁻¹ ^ 2 = ‖x‖ ^ (-4 : ℝ) := by
    simp [← pow_mul]
  have hid := normPlus_inv_mul_jacobian hx
  have hp := (referenceDensity_pos x).ne'
  dsimp [inversionTestFunction]
  grind

/-- The covariance form of the equator GFF is invariant on compact tests supported in the
punctured chart. -/
theorem gffCov_inversionTest (f g : TestFn)
    (hf : tsupport f ⊆ inversionChart)
    (hg : tsupport g ⊆ inversionChart) :
    gffCov (inversionTest f hf) (inversionTest g hg) = gffCov f g := by
  unfold gffCov
  rw [volume_gffKernel_pairing_eq_reference, volume_gffKernel_pairing_eq_reference]
  exact Eq.trans (by
          apply integral_congr_ae
          filter_upwards [gmcReferenceMeasure_ae_ne 0] with x hx
          apply integral_congr_ae
          filter_upwards [gmcReferenceMeasure_ae_ne 0] with y hy
          rw [show (inversionTest f hf) x = inversionTestFunction f x by rfl,
            show (inversionTest g hg) y = inversionTestFunction g y by rfl,
            inversionTestFunction_reference_weight f _ hx,
            inversionTestFunction_reference_weight g _ hy])  integral_integral_gffKernel_inversion 

/-- The Coulomb weight integrated by `coulombMass`. -/
def coulombWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (x : ℂ) : ℝ≥0∞ :=
  (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z k‖)) (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf)

theorem coulombMass_eq_lintegral_coulombWeight (μ : Measure ℂ) :
    coulombMass γ μ α z αinf = ∫⁻ x, coulombWeight γ α z αinf x ∂μ := rfl

theorem measurable_coulombWeight :
    Measurable (coulombWeight γ α z αinf) := by
  have hn : Measurable normPlus := by
    unfold normPlus
    fun_prop
  unfold coulombWeight
  measurability

include hL hy1 hy2

/-- The real power of a point of `[L⁻¹, L]` is at most `L ^ |e|`. -/
theorem coulombWeight_rpow_le :
    y ^ e ≤ L ^ |e| := by
  have hLpos  := lt_of_lt_of_le one_pos hL
  have hypos  := lt_of_lt_of_le (inv_pos.mpr hLpos) hy1
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    gcongr
  · rw [abs_of_nonpos he]
    have h2 : y⁻¹ ≤ L := by
      have := inv_anti₀ (inv_pos.mpr hLpos) hy1
      grind
    rw [show y ^ e = y⁻¹ ^ (-e) by simp [Real.inv_rpow hypos.le, Real.rpow_neg hypos.le]]
    bound

/-- The real power of a point of `[L⁻¹, L]` is at least `L ^ (-|e|)`. -/
theorem coulombWeight_le_rpow :
    L ^ (-|e|) ≤ y ^ e := by
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he, show L ^ (-e) = L⁻¹ ^ e by grind [Real.inv_rpow, Real.rpow_neg]]
    gcongr
  · rw [abs_of_nonpos he, neg_neg]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le one_pos hL)) hy1) hy2 he

omit hL hy1 hy2 in
/-- `ENNReal.rpow` of `ENNReal.ofReal` of a positive real. -/
theorem coulombWeight_rpow_ofReal (hy : 0 < y) :
    ENNReal.rpow (ENNReal.ofReal y) e = ENNReal.ofReal (y ^ e) := by
  simp [ENNReal.ofReal_rpow_of_pos hy]

/-- On a positive interval `[L⁻¹, L]`, real powers are bounded above by `L ^ |e|`. -/
theorem ennreal_rpow_ofReal_le_of_mem_Icc : ENNReal.rpow (ENNReal.ofReal y) e ≤ ENNReal.ofReal (L ^ |e|) := by
  rw [ fun e => coulombWeight_rpow_ofReal e (lt_of_lt_of_le (by positivity) hy1) ]
  grind [ENNReal.ofReal_le_ofReal, coulombWeight_rpow_le]

/-- On a positive interval `[L⁻¹, L]`, real powers are bounded below by `L ^ (-|e|)`. -/
theorem ennreal_ofReal_le_rpow_ofReal_of_mem_Icc : ENNReal.ofReal (L ^ (-|e|)) ≤ ENNReal.rpow (ENNReal.ofReal y) e := by
  rw [ fun e => coulombWeight_rpow_ofReal e (lt_of_lt_of_le (by positivity) hy1) ]
  grind [ENNReal.ofReal_le_ofReal, coulombWeight_le_rpow]

omit hL hy1 hy2

include hb in
/-- The singular factor splits off the distance to a root. -/
theorem coulombWeight_rpow_ofReal_div (ha : 0 < a) :
    ENNReal.rpow (ENNReal.ofReal (a / b)) e =
      ENNReal.rpow (ENNReal.ofReal a) e * ENNReal.rpow (ENNReal.ofReal b) (-e) := by
  rw [ fun e => coulombWeight_rpow_ofReal e (div_pos ha hb) ,  fun e => coulombWeight_rpow_ofReal e ha ,
     fun e => coulombWeight_rpow_ofReal e hb , ← ENNReal.ofReal_mul (by positivity),
    Real.div_rpow ha.le hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]

/-- Powers of a common base multiply by adding exponents. -/
theorem coulombWeight_ofReal_rpow_mul (hL : 0 < L) {s : ℝ} :
    ENNReal.ofReal (L ^ s) * ENNReal.ofReal (L ^ t) = ENNReal.ofReal (L ^ (s + t)) := by
  grind [ENNReal.ofReal_mul, Real.rpow_nonneg, Real.rpow_add]

include hL

/-- A finite product of powers with bases in `[L⁻¹, L]`: upper bound. -/
theorem coulombWeight_prod_le (a e : ι → ℝ) (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L) :
    ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) ≤
      ENNReal.ofReal (L ^ ∑ j ∈ s, |e j|) := by
  have hLpos  := lt_of_lt_of_le one_pos hL
  exact (Finset.prod_le_prod fun j hj =>
          ennreal_rpow_ofReal_le_of_mem_Icc hL (h j hj).1 (h j hj).2 _).trans_eq ((ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg hLpos.le _).symm.trans (by rw [Real.rpow_sum_of_pos hLpos]))

/-- A finite product of powers with bases in `[L⁻¹, L]`: lower bound. -/
theorem coulombWeight_prod_ge (a e : ι → ℝ) (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L) :
    ENNReal.ofReal (L ^ (-∑ j ∈ s, |e j|)) ≤
      ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) := Eq.trans_le (by grind [Finset.sum_neg_distrib, Real.rpow_sum_of_pos]) ((ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg (lt_of_lt_of_le one_pos hL).le _).trans_le (Finset.prod_le_prod fun j hj =>
                                                    ennreal_ofReal_le_rpow_ofReal_of_mem_Icc hL (h j hj).1 (h j hj).2 _))

omit hL

include hδ hδ1 ha1 haA hAL

/-- Bounds `1 ≤ a ≤ A ≤ L δ` with `δ ≤ 1` put `a` in `[L⁻¹, L]`. -/
theorem coulombWeight_base_bounds : 1 ≤ L ∧ L⁻¹ ≤ a ∧ a ≤ L := by
  have hLδ  := mul_le_of_le_one_right (show 0 < L by nlinarith).le hδ1
  have hL1  := (ha1.trans (haA.trans hAL)).trans hLδ
  exact ⟨hL1, (inv_le_one_of_one_le₀ hL1).trans ha1, by linarith⟩

/-- Quotient `a / b` with `1 ≤ a ≤ A ≤ L δ` and `δ ≤ b ≤ B ≤ L` lies in `[L⁻¹, L]`. -/
theorem coulombWeight_quot_bounds {B : ℝ} (hδb : δ ≤ b) (hbB : b ≤ B) (hBL : B ≤ L) :
    L⁻¹ ≤ a / b ∧ a / b ≤ L := by
  obtain ⟨hL1, -, -⟩ := coulombWeight_base_bounds hδ hδ1 ha1 haA hAL
  have hL0  := lt_of_lt_of_le one_pos hL1
  have hb  := lt_of_lt_of_le hδ hδb
  constructor
  · rw [le_div_iff₀ hb]
    exact ((mul_le_mul_of_nonneg_left (hbB.trans hBL) (inv_nonneg.mpr hL0.le)).trans_eq (inv_mul_cancel₀ hL0.ne')).trans ha1
  · rw [div_le_iff₀ hb]
    nlinarith

omit ha1 haA hAL

omit hδ hδ1 in
/-- Quotient bounds far from the origin: `v` is within `w` of `u` and `2 w < u`. -/
theorem coulombWeight_exterior_quot_bounds {u v w : ℝ} (hw0 : 0 ≤ w) (hwu : 2 * w < u)
    (hv1 : u - w ≤ v) (hv2 : v ≤ u + w) : 2⁻¹ ≤ u / v ∧ u / v ≤ 2 := by
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

/-- Near a finite root the Coulomb weight is the root singularity times a bounded factor. -/
theorem coulombWeight_le_root {k : Fin N} (hsep : ∀ j, j ≠ k → 2 * δ ≤ ‖z j - z k‖) (hx : x ∈ Metric.ball (z k) δ) (hxk : x ≠ z k) :
    coulombWeight γ α z αinf x ≤
      ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
        ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) := by
  classical
  set S : ℝ := ∑ j, ‖z j‖ with hS_def
  set L : ℝ := (2 + 2 * S) / δ with hL_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hzS j : ‖z j‖ ≤ S := Finset.single_le_sum  (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have hrδ : ‖x - z k‖ < δ := by grind [Metric.mem_ball, dist_eq_norm]
  have hxn : ‖x‖ ≤ 1 + S := by
    grind [norm_sub_norm_le]
  have ha1 : 1 ≤ normPlus x := le_max_left ..
  have haA : normPlus x ≤ _ := max_le (by linarith) hxn
  have hLδ : L * δ = _ := div_mul_cancel₀ _ hδ.ne'
  have hAL : 1 + S ≤ L * δ := by linarith
  have hBL : 1 + 2 * S ≤ L := by
    rw [hL_def, le_div_iff₀ hδ]
    nlinarith
  obtain ⟨hL1, hLa1, hLa2⟩ := coulombWeight_base_bounds hδ hδ1 ha1 haA hAL
  have hP : ∏ j ∈ Finset.univ.erase k,
        ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z j‖)) (γ * α j) ≤
      ENNReal.ofReal (L ^ ∑ j ∈ Finset.univ.erase k, |γ * α j|) := by
    refine coulombWeight_prod_le _ hL1 _ _ ?_
    intro j hj
    exact coulombWeight_quot_bounds hδ hδ1 ha1 haA hAL (by
        have h1 := hsep j (Finset.ne_of_mem_erase hj)
        have h2 : _ ≤ _ :=
          calc ‖z j - z k‖ ≤ ‖z j - x‖ + ‖x - z k‖ := Eq.trans_le (by simp) (norm_add_le ..)
            _ = ‖x - z j‖ + ‖x - z k‖ := by rw [norm_sub_rev]
        linarith) (by grind [norm_sub_le]) hBL
  have hA : _ ≤
      ENNReal.ofReal (L ^ |γ * α k|) :=
    ennreal_rpow_ofReal_le_of_mem_Icc hL1 hLa1 hLa2 _
  have hI : _ ≤
      ENNReal.ofReal (L ^ |γ * αinf|) :=
    ennreal_rpow_ofReal_le_of_mem_Icc hL1 hLa1 hLa2 _
  unfold coulombWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), show ENNReal.rpow .. =
      ENNReal.rpow (ENNReal.ofReal (normPlus x)) _ *
        ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) by rw [(fun e => coulombWeight_rpow_ofReal_div (norm_pos_iff.mpr (sub_ne_zero.mpr hxk)) e (by positivity)), neg_mul]]
  generalize ENNReal.rpow _ (-γ * α k) = R
  calc _ ≤ ((ENNReal.ofReal (L ^ |γ * α k|) * R) *
        ENNReal.ofReal (L ^ ∑ j ∈ Finset.univ.erase k, |γ * α j|)) *
        ENNReal.ofReal (L ^ |γ * αinf|) := by gcongr
    _ = (ENNReal.ofReal (L ^ |γ * α k|) *
        ENNReal.ofReal (L ^ ∑ j ∈ Finset.univ.erase k, |γ * α j|) *
        ENNReal.ofReal (L ^ |γ * αinf|)) * R := by ring
    _ = ENNReal.ofReal (L ^ (|γ * α k| + ∑ j ∈ Finset.univ.erase k, |γ * α j| +
        |γ * αinf|)) * R := by
      simp [coulombWeight_ofReal_rpow_mul (lt_of_lt_of_le one_pos hL1)]
    _ = _ := by simp

/-- Away from the finite roots and from infinity the Coulomb weight is bounded. -/
theorem coulombWeight_le_bulk (hRr : 0 ≤ Rr) (hx : ‖x‖ ≤ Rr) (hxz : ∀ k, δ ≤ ‖x - z k‖) :
    coulombWeight γ α z αinf x ≤
      ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) := by
  set S : ℝ := ∑ j, ‖z j‖ with hS_def
  set L : ℝ := (1 + Rr + S) / δ with hL_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hzS j : _ ≤ S := Finset.single_le_sum (f := fun i => ‖z i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have ha1 : 1 ≤ normPlus x := le_max_left ..
  have haA : normPlus x ≤ 1 + Rr := max_le (by linarith) (by linarith)
  have hLδ : L * δ = _ := div_mul_cancel₀ _ hδ.ne'
  have hAL : 1 + Rr ≤ L * δ := by linarith
  have hBL : Rr + S ≤ L := by
    rw [hL_def, le_div_iff₀ hδ]
    nlinarith
  obtain ⟨hL1, hLa1, hLa2⟩ := coulombWeight_base_bounds hδ hδ1 ha1 haA hAL
  exact (mul_le_mul' (by
      refine coulombWeight_prod_le Finset.univ hL1 _ _ ?_
      grind [norm_sub_le, coulombWeight_quot_bounds]) (ennreal_rpow_ofReal_le_of_mem_Icc hL1 hLa1 hLa2 _)).trans_eq (coulombWeight_ofReal_rpow_mul (by positivity))

omit hδ hδ1

include hRr hz hx

/-- Far out the Coulomb weight is comparable to the power at infinity: upper bound. -/
theorem coulombWeight_le_exterior :
    coulombWeight γ α z αinf x ≤
      ENNReal.ofReal (2 ^  ∑ j, |γ * α j| ) *
        ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) := by
  have hnp : normPlus x = _ := max_eq_right (hRr.trans hx.le)
  have hprod := coulombWeight_prod_le Finset.univ one_le_two (fun j => ‖x‖ / ‖x - z j‖) (fun j => γ * α j) fun j _ =>
    coulombWeight_exterior_quot_bounds (norm_nonneg _) (by grind)
      (by grind [norm_sub_norm_le]) (norm_sub_le ..)
  unfold coulombWeight
  rw [hnp]
  gcongr

/-- Far out the Coulomb weight is comparable to the power at infinity: lower bound. -/
theorem coulombWeight_ge_exterior :
    ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
        ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ≤
      coulombWeight γ α z αinf x := by
  have hnp : normPlus x = _ := max_eq_right (hRr.trans hx.le)
  have hprod := coulombWeight_prod_ge Finset.univ one_le_two (fun j => ‖x‖ / ‖x - z j‖) (fun j => γ * α j) fun j _ =>
    coulombWeight_exterior_quot_bounds (norm_nonneg _) (by grind)
      (by grind [norm_sub_norm_le]) (norm_sub_le ..)
  unfold coulombWeight
  rw [hnp]
  gcongr

end DOZZ.Proofs
