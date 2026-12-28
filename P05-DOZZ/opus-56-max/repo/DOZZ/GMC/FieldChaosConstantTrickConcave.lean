module

public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Hypergeom.Planar.RadialCriteria
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.FieldGaussianCommonScalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFF.RadialEnergy
public import DOZZ.GFFStructure.CirclePotential
public import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.FieldChaosConvexPower

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory Filter Topology Metric
open scoped ENNReal Distributions NNReal CompactlySupported

namespace DOZZ.Proofs

/-- The deterministic reference density is integrable on the whole plane. -/
theorem gmcReferenceMeasure_univ_ne_top :
    gmcReferenceMeasure Set.univ ≠ ∞ := by
  let B : Set ℂ := Metric.ball 0 1
  let f (x : ℂ) := ENNReal.ofReal (normPlus x ^ (-4 : ℝ))
  have hBallVolume : volume B ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono  Metric.ball_subset_closedBall ).trans_lt
      (by simp)
  have htailReal : IntegrableOn (fun x : ℂ => ‖x‖ ^ (-4 : ℝ)) Bᶜ volume := by
    apply (DOZZ.Proofs.integrableOn_norm_rpow_ball_compl_iff _ 1 (by norm_num)).2
    norm_num
  have htotal :  ∫⁻ x, f x ∂volume  ≠ ∞ := by
    rw [← lintegral_add_compl f Metric.isOpen_ball.measurableSet]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_of_lt (lt_of_le_of_lt ((setLIntegral_mono (s := B) (f := f) (g := fun _ : ℂ => (1 : ℝ≥0∞))
                                   measurable_const fun x hx => by
                                simp only [f]
                                exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos (le_max_left .. : 1 ≤ normPlus x) (by norm_num))).trans_eq (by simp)) (lt_top_iff_ne_top.mpr hBallVolume)),
        ne_of_lt (lt_of_le_of_lt (setLIntegral_mono (s := Bᶜ) (f := f)
                               (g := fun x : ℂ => ENNReal.ofReal (‖x‖ ^ (-4 : ℝ))) (by fun_prop)
                               fun x hx => by
                                have hxnorm : 1 ≤ ‖x‖ := by
                                  change ¬ x ∈ Metric.ball _ 1 at hx
                                  simp_all
                                grind [normPlus]) (lt_top_iff_ne_top.mpr (by
        change Integrable _ _ at htailReal
        rw [← ofReal_integral_eq_lintegral_ofReal htailReal (ae_of_all _  fun x => Real.rpow_nonneg (norm_nonneg x) _  : 0 ≤ᵐ[volume.restrict Bᶜ]
           fun x : ℂ => ‖x‖ ^ (-4 : ℝ) )]
        simp)))⟩
  change (volume.withDensity f) Set.univ ≠ ∞
  simp_all

variable {Ω : Type*} {x : ℂ} {f : TestFn} {a : ℂ} {ι : Type*} [MeasurableSpace Ω] {c : ℝ}
  {U : Set ℂ} {P : Measure Ω} {dens g : ℂ → ℝ} (hc : c ≠ 0) {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ}
  (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {K : Set ℂ} (γ : ℝ) (hK : IsCompact K)
  (hKU : K ⊆ U)

include hY hK hKU in
/-- The deterministic reference measure of an admissible logarithmic regularization is finite on
every compact subset of its chart. -/
theorem admissible_logRegularization_reference_measure_ne_top :
    logRegularizationReference U dens K ≠ ∞ := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hY.densityContinuous.mono hKU)
  let B₀  := max B 0
  have hpoint : ∀ x ∈ K, ENNReal.ofReal (dens x) ≤ ENNReal.ofReal B₀ := by
    intro x hx
    have hle : dens x ≤ B₀ := by
      dsimp [B₀]
      exact le_trans (hB (Set.mem_image_of_mem dens hx)) (by simp)
    gcongr
  have hKmeas  := hK.isClosed.measurableSet
  rw [logRegularizationReference, withDensity_apply _ hKmeas]
  apply ne_of_lt
  calc
    _ ≤
        ∫⁻ x in K, ENNReal.ofReal B₀ ∂volume.restrict U := by
          apply setLIntegral_mono' <;> assumption
    _ = ENNReal.ofReal B₀ * (volume.restrict U) K := by
          simp
    _ ≤ ENNReal.ofReal B₀ * volume K := by
          gcongr
          exact Measure.restrict_le_self
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Under a finite-dimensional centered Gaussian law, the product of two Wick weights times any
nonnegative measurable observable is the two-root Cameron--Martin shift, with the cross-covariance
factor separated from the normalized joint tilt. No nonsingularity assumption is used. -/
theorem finite_gaussian_wick_pair_tilt [Fintype ι] {Z : Ω → ι → ℝ} (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (p q : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω,
      ENNReal.ofReal (Real.exp (γ * Z ω p - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Z ω p))) *
      ENNReal.ofReal (Real.exp (γ * Z ω q - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Z ω q))) * F (Z ω) ∂P) =
    ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
      (DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
        DOZZ.gaussianCovariance P (fun ω => Z ω q) (fun ω => Z ω p)))) *
      (∫⁻ ω, F (fun i => Z ω i + γ *
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω p) + γ *
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω q)) ∂P) := by
  classical
  let a (i : ι) := (if i = p then γ else 0) + (if i = q then γ else 0)
  have hsum (g : ι → ℝ) : (∑ i, a i * g i) = γ * g p + γ * g q := by
    simp [a, add_mul, Finset.sum_add_distrib]
  have hlinear ω  := hsum (Z ω)
  have hrow i :
      (∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j) =
        γ * DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω p) +
          γ * DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω q) := by
    calc
      _ = (∑ j, (if j = p then γ else 0) *
            DOZZ.gaussianCovariance P (fun ω => Z ω i) fun ω => Z ω j) +
          ∑ j, (if j = q then γ else 0) *
            DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
              rw [← Finset.sum_add_distrib]
              grind
      _ = _ := by
        simp
  have hweight ω :
      Real.exp (γ * Z ω p - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P fun ω => Z ω p) *
        Real.exp (γ * Z ω q - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P fun ω => Z ω q) =
      Real.exp (γ ^ 2 / 2 *
          (DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
            DOZZ.gaussianCovariance P (fun ω => Z ω q) fun ω => Z ω p)) *
        Real.exp ((∑ i, a i * Z ω i) -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, hlinear ω, show (∑ i, ∑ j, a i *
      DOZZ.gaussianCovariance .. * a j) =
      γ ^ 2 * DOZZ.gaussianVariance .. +
      γ ^ 2 * DOZZ.gaussianVariance P (fun ω => Z ω q) +
      γ ^ 2 * DOZZ.gaussianCovariance P _ (fun ω => Z ω q) +
      γ ^ 2 * DOZZ.gaussianCovariance P (fun ω => Z ω q) _ by
        calc
          _ = ∑ i, a i * (γ * DOZZ.gaussianCovariance .. +
              γ * DOZZ.gaussianCovariance ..) := by
                apply Finset.sum_congr rfl
                intro i hi
                calc
                  _ = ∑ j, a i * (DOZZ.gaussianCovariance P
                        (fun ω => Z ω i) (fun ω => Z ω j) * a j) := by
                        ring_nf
                  _ = a i * ∑ j, DOZZ.gaussianCovariance P
                        (fun ω => Z ω i) (fun ω => Z ω j) * a j := by
                        rw [Finset.mul_sum]
                  _ = _ := by rw [hrow]
          _ = ∑ i, ((a i * (γ * DOZZ.gaussianCovariance P
                (fun ω => Z ω i) fun ω => Z ω p)) +
              (a i * (γ * DOZZ.gaussianCovariance P
                (fun ω => Z ω i) fun ω => Z ω q))) := by
                grind
          _ = (∑ i, a i * (γ * DOZZ.gaussianCovariance ..)) +
              ∑ i, a i * (γ * DOZZ.gaussianCovariance ..) := by
                rw [Finset.sum_add_distrib]
          _ = γ * (γ * DOZZ.gaussianCovariance .. +
              γ * DOZZ.gaussianCovariance P (fun ω => Z ω q) _) +
              γ * (γ * DOZZ.gaussianCovariance P
                _ (fun ω => Z ω q) +
              γ * DOZZ.gaussianCovariance P (fun ω => Z ω q) fun ω => Z ω q) := by
                rw [hsum _, hsum _]
                ring
          _ = _ := by
                simp only [DOZZ.gaussianVariance]
                ring]
    ring_nf
  let c  := ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
    (DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
      DOZZ.gaussianCovariance P (fun ω => Z ω q) fun ω => Z ω p)))
  calc
    _ = ∫⁻ ω, c * ENNReal.ofReal (Real.exp ((∑ i, a i * Z ω i) -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2)) *
          F (Z ω) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        rw [← ENNReal.ofReal_mul (by positivity), hweight ω,
          ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ ω, c * (ENNReal.ofReal (Real.exp ((∑ i, a i * Z ω i) -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2)) *
          F (Z ω)) ∂P := by
        grind
    _ = c * (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, a i * Z ω i) -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2)) *
          F (Z ω) ∂P) := by
        rw [lintegral_const_mul' c _ (by simp [c])]
    _ = _ := by
      rw [DOZZ.Proofs.finite_gaussian_tilt hZ a F hF]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [] with ω
      congr 1
      funext i
      rw [hrow i]
      ring

include hY hK hKU in
/-- A mixed pair of fine Wick roots from two compatible admissible regularizations is controlled
by the first regularization's coarse barrier. The cutoff scales and roots may vary independently.
This is the pointwise mixed-kernel estimate used before integrating over the spatial variables. -/
theorem compatible_two_root_wick_pair_good_barrier_power_bound_BarrierCauchyLocalEstimates {ε₁ : ℝ} {Z : Ω → ℝ → ℂ → ℝ} (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z) (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z) (b₁ b₂ : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), Real.exp (-(k : ℝ)) ≤ min ε₀ ε₁ →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ min ε₀ ε₁ → ε ≤ Real.exp (-(k : ℝ)) →
        0 < δ → δ ≤ min ε₀ ε₁ → δ ≤ Real.exp (-(k : ℝ)) → ∀ κ : ℝ,
    ∀ x y : ℂ, x ∈ K → y ∈ K →
      ‖x - y‖ ≤ Real.exp (-(k : ℝ)) → 0 < ‖x - y‖ →
      ∀ ρ : ℝ, ρ = max ‖x - y‖ (max ε δ) →
      Real.log (1 / ρ) - 1 < (k : ℝ) →
      ∀ η g a : ℝ, 0 < η → η < 1 → 0 < g → a < 2 * g →
      C < (k : ℝ) → C ≤ η * (k : ℝ) →
      2 * g * C + 1 ≤ η * (2 * g - a) * (k : ℝ) →
      0 ≤ κ →
      g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
          (g * (if b₁ then Y else Z) ω ε x - g ^ 2 / 2 * gaussianVariance P
            (fun ω => (if b₁ then Y else Z) ω ε x))) *
        ENNReal.ofReal (Real.exp
          (g * (if b₂ then Y else Z) ω δ y - g ^ 2 / 2 * gaussianVariance P
            (fun ω => (if b₂ then Y else Z) ω δ y))) *
        Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) x ≤ a * (k : ℝ)}
          (fun _ => 1) ω ∂P ≤
        ENNReal.ofReal ((Real.exp (g ^ 2 * C +
          ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) * ‖x - y‖ ^ (-κ))) := by
  rcases hYZ with ⟨hJoint, hCov, hCoarse, hOffDiagonal, hFixedCoarse⟩
  obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
  obtain ⟨CmY, hCmY, hmixY⟩ := hY.coarseMixedBound K hK hKU
  obtain ⟨CmZ, hCmZ, hmixZ⟩ := hCoarse K hK hKU
  obtain ⟨Cyy, hCyy, hcovYY⟩ := hY.covarianceBound K hK hKU
  obtain ⟨Czz, hCzz, hcovZZ⟩ := hZ.covarianceBound K hK hKU
  obtain ⟨Cyz, hCyz, hcovYZ⟩ := hCov K hK hKU
  let C₀  := Cv + CmY + CmZ + Cyy + Czz + Cyz
  have hC₀nonneg : 0 ≤ C₀ := by
    positivity
  have hCzzC : Czz ≤ C₀ := by linarith
  refine ⟨C₀, hC₀nonneg, ?_⟩
  intro k hkcut ε δ hε hεcut₀ hεcut hδ hδcut₁ hδcut κ
    x y hx hy hxy hxypos ρ hρdef hfloor
  let r  := Real.exp (-k)
  let q (i : Fin 3) := if i = 0 then (true, r, x) else if i = 1 then (b₁, ε, x) else (b₂, δ, y)
  let V : Ω → Fin 3 → ℝ := fun ω i =>
    if (q i).1 then Y ω (q i).2.1 (q i).2.2 else Z ω (q i).2.1 (q i).2.2
  have hlog : Real.log (1 / max ‖x - y‖ (max r δ)) = k := by
    rw [show max ‖x - y‖ (max r δ) = r by grind [max_eq_left]]
    simp [r]
  have hcovV₂ : |gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω 2) - k| ≤ C₀ := by
    cases b₂ with
    | false =>
        grind [min_le_left, min_le_right]
    | true =>
        grind [min_le_left]
  have hcovComm f g :
      gaussianCovariance P f g = gaussianCovariance P g f := by
    apply integral_congr_ae
    apply ae_of_all <;> grind
  intro η g a hη hη1 hg hag hCk hCeta hgap hκ hκexp
  have hpair := finite_gaussian_wick_pair_good_barrier_power_bound V (by
      apply hJoint 3 q
      intro i
      fin_cases i
      · grind
      · grind
      grind) g hg (by linarith) (by grind) ((show ρ ≤ Real.exp (-k) by bound).trans (by simp)) 1 (by decide) hag hη hη1 hCeta hgap (by
      have h := hvar k (le_trans hkcut (by simp)) x hx
      grind) (by
      cases b₁ with
      | false =>
          have hεcutZ  := le_min
            (le_trans hεcut₀ (min_le_right _ _)) hεcut
          grind [min_le_left]
      | true =>
          grind [min_le_left]) hcovV₂ hxypos (by grind) (by
      have h' : |gaussianCovariance P (fun ω => V ω 1)
          (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ C₀ := by
        cases b₁ with
        | true =>
          cases b₂ with
          | true =>
            grind [min_le_left]
          | false =>
            grind [min_le_left, min_le_right]
        | false =>
          cases b₂ with
          | true =>
            grind [min_le_left, min_le_right, norm_sub_rev]
          | false =>
            have h := hcovZZ ε δ hε (le_trans hεcut₀ (by simp))
              hδ (le_trans hδcut₁ (by simp)) x hx y hy
            have h' : |gaussianCovariance P (fun ω => V ω 1)
                (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ Czz := by
              simpa [V, q, hρdef] using h
            exact h'.trans hCzzC
      have hupper := (abs_le.mp h').2
      linarith) hfloor hκ hκexp
  cases b₁ <;> cases b₂ <;> simpa [V, q, r] using hpair

/-- Subtraction preserves convergence in measure for real-valued families. -/
theorem tendstoInMeasure_sub {l : Filter ι} {F : ι → Ω → ℝ} (G : ι → Ω → ℝ) {Flim : Ω → ℝ} (Glim : Ω → ℝ) (hF : TendstoInMeasure P F l Flim) (hG : TendstoInMeasure P G l Glim) :
    TendstoInMeasure P (fun i ω => F i ω - G i ω) l
      (fun ω => Flim ω - Glim ω) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let δ  := ε / 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ((tendstoInMeasure_iff_norm).mp hF δ (by positivity)).add ((tendstoInMeasure_iff_norm).mp hG δ (by positivity))) ?_ ?_
  · positivity
  · intro i
    exact (measure_mono (by
        intro ω hω
        have htriangle :
            ‖ F i ω - G i ω  - (Flim ω - Glim ω)‖ ≤
              ‖_ - Flim ω‖ + ‖G .. - Glim ω‖ := Eq.trans_le (by ring_nf) (norm_sub_le ..)
        grind)).trans (measure_union_le  {ω | δ ≤ ‖F i ω - Flim ω‖}   {ω | δ ≤ ‖G i ω - Glim ω‖} )

include hc in
/-- Real dilation on the complex plane scales area by the inverse square. -/
theorem complexVolume_map_smul :
    Measure.map (fun z : ℂ => c • z) volume =
      ENNReal.ofReal  |(c ^ 2)⁻¹|  • volume := by
  simpa using  Measure.map_addHaar_smul (μ := (volume : Measure ℂ)) hc

/-- A positive complex dilation maps a centered closed disk to the disk with its scaled radius. -/
theorem complex_affine_image_closedBall {R : ℝ} (hc : 0 < c) :
    (fun z  => a + c • z) '' Metric.closedBall 0 R =
      Metric.closedBall a (c * R) := by
  have hdist x : dist (a + c • x) a = c * dist x 0 := by
    simp [abs_of_pos hc]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, hdist]
    bound
  · intro hy
    let x  :=  c⁻¹  • (y - a)
    refine ⟨x, by
        rw [Metric.mem_closedBall, show dist .. = c⁻¹ * dist y a by
            calc
              dist ( c⁻¹  • (y - a)) 0 = ‖ c⁻¹  • (y - a)‖ := by
                simp
              _ = c⁻¹ * ‖y - a‖ := by
                simp_all
              _ = c⁻¹ * dist .. := by rw [dist_eq_norm]]
        exact (mul_le_mul_of_nonneg_left (by assumption) (by positivity)).trans_eq (by field_simp), ?_⟩
    calc
      a + c •   c⁻¹  • (y - a)  = a + (y - a) := by
        simp [hc.ne']
      _ = y := by abel

include hc in
/-- Integral form of the affine change of variables on a restricted planar domain. The inverse
Jacobian appears because the affine map is pushed forward. -/
theorem complex_integral_affine_restrict (himage : MeasurableSet ((fun z  => a + c • z) '' K)) (hg : Measurable g) :
     ∫ y, g y ∂volume.restrict ((fun z  => a + c • z) '' K)  =
       |(c ^ 2)⁻¹| ⁻¹ *
        ∫ x, g (a + c • x) ∂volume.restrict K := by
  let J : ℝ := (c ^ 2)⁻¹
  have hint := integral_map (show Measurable  fun z  => a + c • z by fun_prop).aemeasurable (hg.aestronglyMeasurable : AEStronglyMeasurable g (Measure.map (fun z  => a + c • z)
      (volume.restrict K)))
  rw [show Measure.map .. = ENNReal.ofReal _ • volume.restrict _ by
      let f (z : ℂ) := a + c • z
      calc
        _ = (Measure.map f volume).restrict _ := by
          rw [Measure.restrict_map (by fun_prop) himage, Set.preimage_image_eq _ (by
              intro x y hxy
              have hsmul  := add_left_cancel hxy
              simp_all)]
        _ = (ENNReal.ofReal  _  • volume).restrict (f '' K) := by
          rw [show Measure.map (fun z : ℂ => a + c • z) (volume : Measure ℂ) = ENNReal.ofReal  |(c ^ 2)⁻¹|  • volume by
              calc
                _ =
                    (Measure.map (fun z  => c • z) volume).map  fun z => a + z  := by
                      rw [show (fun z  => a + c • z) =
                  (fun z => a + z) ∘  fun z  => c • z  by rfl, ← Measure.map_map (measurable_const_add a) (measurable_const_smul c)]
                _ = (ENNReal.ofReal  |(c ^ 2)⁻¹|  • volume).map  fun z => a + z  := by
                      rw [complexVolume_map_smul hc]
                _ = _ := by
                      simp [Measure.IsAddLeftInvariant.map_add_left_eq_self  a]]
        _ = ENNReal.ofReal  |(c ^ 2)⁻¹|  • volume.restrict (f '' K) := by
          simp, integral_smul_measure] at hint
  have hcoef : (ENNReal.ofReal  |(c ^ 2)⁻¹| ).toReal = J := (ENNReal.toReal_ofReal (abs_nonneg _)).trans ((abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hc))).trans rfl)
  have hsource : J *  ∫ y, g y ∂volume.restrict ((fun z  => a + c • z) '' K)  =
      ∫ x, g (a + c • x) ∂volume.restrict K := by
    simp_all
  grind

def inversionChart : Set ℂ := {0}ᶜ

/-- The usual inversion map as an open partial homeomorphism of the punctured plane. -/
def complexInvOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z => z⁻¹
  invFun := fun z => z⁻¹
  source := inversionChart
  target := inversionChart
  map_source' := by
    intro z hz
    exact inv_ne_zero hz
  map_target' := by
    intro z hz
    exact inv_ne_zero hz
  left_inv' := by
    intro z hz
    exact inv_inv z
  right_inv' := by
    intro z hz
    exact inv_inv z
  continuousOn_toFun := by
    simpa [inversionChart] using (continuousOn_inv₀ : ContinuousOn (fun z : ℂ => z⁻¹) {0}ᶜ)
  continuousOn_invFun := by
    simpa [inversionChart] using (continuousOn_inv₀ : ContinuousOn (fun z : ℂ => z⁻¹) {0}ᶜ)
  open_source := by exact isOpen_compl_singleton
  open_target := by exact isOpen_compl_singleton

@[simp] theorem complexInvOpenPartialHomeomorph_source :
    complexInvOpenPartialHomeomorph.source = inversionChart := rfl

@[simp] theorem complexInvOpenPartialHomeomorph_target :
    complexInvOpenPartialHomeomorph.target = inversionChart := rfl

/-- Dividing the distance scale by a positive factor changes its clipped logarithm by at most
the absolute logarithm of that factor. -/
theorem inversion_logmax_div_scale_bound {q t : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hc : 0 < c) :
    |Real.log (max (q / c) t) - Real.log (max q t)| ≤ |Real.log c| := by
  let A := max (q / c) t
  let B := max q t
  let C := max q (t * c)
  have hB  := lt_of_lt_of_le ht (le_max_right q t)
  have hAeq : A = C / c := by
    dsimp [A, C]
    by_cases h : q / c ≤ t
    · rw [max_eq_right h, max_eq_right ((div_le_iff₀ hc).mp h)]
      field_simp
    · have h' : t ≤ _ := le_of_not_ge h
      rw [max_eq_left h', max_eq_left ((le_div_iff₀ hc).mp h')]
  by_cases h1 : 1 ≤ c
  · have hBscale : B ≤ c * B := by nlinarith
    have hCB : C ≤ c * B := by
      apply max_le
      · grind
      · exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (le_max_right q t) hc.le)
    have hlogB_C  := Real.log_le_log hB (max_le_max le_rfl (by nlinarith) : B ≤ C)
    have hlogC_cB : Real.log C ≤ Real.log c + Real.log B := by
      rw [← Real.log_mul hc.ne' hB.ne']
      gcongr
    grind [Real.log_div]
  · have hcB_C : c * B ≤ C := by
      change c * max .. ≤ max ..
      by_cases hqt : q ≤ t
      · rw [max_eq_right hqt]
        grind
      · rw [max_eq_left (le_of_not_ge hqt)]
        exact LE.le.trans (by nlinarith) (le_max_left ..)
    have hlogC_B  := Real.log_le_log (lt_of_lt_of_le (mul_pos ht hc) (le_max_right q _)) (max_le (le_max_left ..)
                              (le_trans (mul_le_of_le_one_right ht.le (le_of_not_ge h1)) (le_max_right ..)))
    have hlogcB_C : Real.log c + Real.log B ≤ Real.log C := by
      rw [← Real.log_mul hc.ne' hB.ne']
      gcongr
    grind [Real.log_div]

/-- The distance between inverted points has the exact product denominator, including the
coincident-point case. -/
theorem complexInv_distance_of_ne_zero {y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x⁻¹ - y⁻¹‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by field_simp, norm_div, norm_mul, norm_sub_rev]

/-- Pulling an admissible logarithmic cutoff family through inversion preserves admissibility on
the punctured chart. The regular part changes by the two logarithms of the chart coordinates. -/
theorem isAdmissibleLogRegularization_complexInv (hY : IsAdmissibleLogRegularization P inversionChart dens ε₀ Y) :
    IsAdmissibleLogRegularization P inversionChart dens ε₀
       fun ω ε x => Y ω ε x⁻¹  := by
  classical
  let U := inversionChart
  refine ⟨?_, hY.openChart, hY.densityContinuous, hY.densityPositive, hY.cutoffPositive,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε
    exact (hY.measurableAtScale ε).comp (measurable_fst.prodMk (measurable_snd.inv))
  · intro n q hq
    exact hY.gaussian n (fun i => ((q i).1, ((q i).2)⁻¹)) (by assumption)
  · intro K hK hKU
    obtain ⟨B, hB, hBbound⟩ := (show ∃ B , 0 ≤ B ∧ ∀ x ∈ K, |Real.log ‖x‖| ≤ B by
        by_cases hne : K.Nonempty
        · let f (x : ℂ) := |Real.log ‖x‖|
          have hf : ContinuousOn f K := by
            apply ContinuousOn.abs
            apply Real.continuousOn_log.comp continuous_norm.continuousOn
            intro x hx
            exact norm_ne_zero_iff.mpr (hKU hx)
          obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hf
          refine ⟨f x, abs_nonneg _, ?_⟩
          assumption
        · refine ⟨0, le_rfl, ?_⟩
          intro x hx
          exact (hne ⟨x, hx⟩).elim)
    obtain ⟨C, hC, hCov⟩ := hY.covarianceBound ((fun x  => x⁻¹) '' K) (by
        apply hK.image_of_continuousOn
        exact continuousOn_inv₀.mono hKU) (by
        rintro z ⟨x, hx, rfl⟩
        exact inv_ne_zero (hKU hx))
    refine ⟨C + 4 * B, by positivity, ?_⟩
    intro ε δ hε hε₀ hδ hδ₀ x hx y hy
    have hx0  := hKU hx
    have hy0  := hKU hy
    have hdist := complexInv_distance_of_ne_zero hx0 hy0
    let t := max ε δ
    have hlog := inversion_logmax_div_scale_bound (q := ‖x - y‖) (t := t)
      (c := ‖x‖ * ‖y‖) (norm_nonneg _) (by positivity) (by positivity)
    have hlogc : |Real.log (‖x‖ * ‖y‖)| ≤ 2 * B := by
      rw [Real.log_mul (norm_ne_zero_iff.mpr hx0) (norm_ne_zero_iff.mpr hy0)]
      exact ((abs_add_le _ _).trans (add_le_add (hBbound x hx) (hBbound y hy))).trans_eq (by ring)
    rw [show (gaussianCovariance P _ _ -
          Real.log _) =
        (gaussianCovariance P _ _ -
          Real.log (1 / max ‖x⁻¹ - y⁻¹‖ t)) +
          (Real.log (1 / max ‖x⁻¹ - y⁻¹‖ t) - Real.log (1 / max ‖x - y‖ t)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hCov ε δ hε hε₀ hδ hδ₀ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩) (by
        grind [Real.log_inv]))
  · intro K hK hKU
    obtain ⟨C, hC, hvar⟩ := hY.coarseVarianceBound ((fun x  => x⁻¹) '' K) (hK.image_of_continuousOn (continuousOn_inv₀.mono hKU)) (by
        rintro z ⟨x, hx, rfl⟩
        exact inv_ne_zero (hKU hx))
    refine ⟨C, hC, ?_⟩
    intro k hk x hx
    apply hvar <;> grind
  · intro K hK hKU
    obtain ⟨C, hC, hvar⟩ := hY.coarseMixedBound ((fun x  => x⁻¹) '' K) (hK.image_of_continuousOn (continuousOn_inv₀.mono hKU)) (by
        rintro z ⟨x, hx, rfl⟩
        exact inv_ne_zero (hKU hx))
    refine ⟨C, hC, ?_⟩
    intro k hk ε hε hεk x hx
    apply hvar <;> grind
  · obtain ⟨H, hHcont, hHlim⟩ := hY.offDiagonalLimit
    let H' (x y : ℂ) := H x⁻¹ y⁻¹ + Real.log ‖x‖ + Real.log ‖y‖
    refine ⟨H', ?_, ?_⟩
    · have hlog : ContinuousOn (fun x  => Real.log ‖x‖) U := by
        apply Real.continuousOn_log.comp continuous_norm.continuousOn
        intro x hx
        exact norm_ne_zero_iff.mpr hx
      have hpair : ContinuousOn (fun p  => (p.1⁻¹, p.2⁻¹)) (U ×ˢ U) := by
        apply ContinuousOn.prodMk
        · exact continuousOn_inv₀.comp continuous_fst.continuousOn fun p hp => hp.1
        · exact continuousOn_inv₀.comp continuous_snd.continuousOn fun p hp => hp.2
      change ContinuousOn
        (fun p : _ => _ + _)
        (U ×ˢ U)
      rw [show (fun p : ℂ × ℂ => H .. + Real.log _ + Real.log _) =
            (fun p => H .. + (Real.log _ + Real.log ‖p.2‖)) by
          funext p
          ring]
      exact (show ContinuousOn .. by
          apply hHcont.comp hpair
          intro p hp
          exact ⟨inv_ne_zero hp.1, inv_ne_zero hp.2⟩).add ((hlog.comp continuous_fst.continuousOn fun p hp => hp.1).add (hlog.comp continuous_snd.continuousOn (by intro p hp; exact hp.2)))
    · intro K hK hKU s hs η hη
      have hMexists : ∃ M , 0 < M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
        by_cases hne : Set.Nonempty K
        · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
          refine ⟨max 1 ‖x‖, by positivity, ?_⟩
          intro y hy
          exact (hmax hy).trans (by simp)
        · exact ⟨1, by norm_num, fun y hy => (hne ⟨y, hy⟩).elim⟩
      obtain ⟨M, hMpos, hMbound⟩ := hMexists
      obtain ⟨δ, hδ, hlim⟩ := hHlim ((fun x  => x⁻¹) '' K) (by
          apply hK.image_of_continuousOn
          exact continuousOn_inv₀.mono hKU) (by
          rintro z ⟨x, hx, rfl⟩
          exact inv_ne_zero (hKU hx)) (s / M ^ 2)
        (by positivity) η hη
      refine ⟨δ, hδ, ?_⟩
      intro ε ε' hε hεlim hε' hε'lim x hx y hy hsep
      have hx0  := hKU hx
      have hy0  := hKU hy
      have hdist := complexInv_distance_of_ne_zero hx0 hy0
      have hsrc := hlim ε ε' hε hεlim hε' hε'lim
        (x⁻¹) ⟨x, hx, rfl⟩ (y⁻¹) ⟨y, hy, rfl⟩ (by
          rw [hdist]
          exact (div_le_div_of_nonneg_left hs.le (by positivity) (((mul_le_mul_of_nonneg_right (hMbound x hx) (norm_nonneg y)).trans (mul_le_mul_of_nonneg_left (hMbound y hy) hMpos.le)).trans_eq (by ring))).trans ((div_le_div_iff₀ (by positivity) (by positivity)).2
                            (mul_le_mul_of_nonneg_right hsep (le_of_lt (by positivity)))))
      rwa [← show Real.log (1 / ‖x⁻¹ - y⁻¹‖) + H .. =
          Real.log _ + H' .. by
          rw [hdist, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div (ne_of_gt (by linarith)) (by positivity),
            Real.log_mul (norm_ne_zero_iff.mpr hx0) (norm_ne_zero_iff.mpr hy0)]
          ring]
  · obtain ⟨coarseKernel, hcoarse⟩ := hY.fixedCoarseLimit
    refine ⟨fun k x y => coarseKernel k x⁻¹ y⁻¹, ?_⟩
    intro K hK hKU k hk η hη
    obtain ⟨δ, hδ, hlim⟩ := hcoarse ((fun x  => x⁻¹) '' K) (by
        apply hK.image_of_continuousOn
        exact continuousOn_inv₀.mono hKU) (by
        rintro z ⟨x, hx, rfl⟩
        exact inv_ne_zero (hKU hx)) k hk η hη
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hεlim x hx y hy
    apply hlim <;> grind

/-- The planar Jacobian pullback of a real test function by complex inversion. -/
def inversionTestFunction (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  f x⁻¹ * (‖x‖ ^ 2)⁻¹ ^ 2

variable (hf : tsupport (f : ℂ → ℝ) ⊆ inversionChart)

include hf

/-- A test supported away from zero remains compactly supported after Jacobian pullback. -/
theorem inversionTestFunction_hasCompactSupport :
    HasCompactSupport (inversionTestFunction f) := by
  apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image_of_continuousOn (continuousOn_inv₀.mono hf))
  intro x hx
  exact ⟨x⁻¹, subset_tsupport _ fun h => hx (by simp [inversionTestFunction, h]), inv_inv x⟩

/-- A Jacobian pullback of a smooth compact test is smooth at the omitted point as well:
it vanishes in a neighborhood of zero because the original test has bounded support. -/
theorem inversionTestFunction_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (inversionTestFunction f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
      f.hasCompactSupport.isBounded
    let B  := max R 0 + 1
    have hB : 0 < B := by positivity
    have hR' : ∀ y ∈ tsupport f, ‖y‖ < B := by
      grind [mem_closedBall, dist_zero_right]
    have heq : inversionTestFunction f =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds _ (inv_pos.mpr hB)] with y hy
      by_cases hy0 : y = 0
      · simp [inversionTestFunction, hy0]
      · have hyn  := norm_pos_iff.mpr hy0
        have hsmall : ‖y‖ < B⁻¹ := by simp_all
        have hlarge : B < ‖y⁻¹‖ := by
          rw [norm_inv]
          exact (lt_inv_comm₀ hB hyn).mpr hsmall
        grind [inversionTestFunction, image_eq_zero_of_notMem_tsupport]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (f.contDiff.contDiffAt.comp x (by fun_prop)).mul (((contDiff_norm_sq ℝ).contDiffAt.inv (by positivity)).pow 2)

omit hf

/-- The actual compact test representing the inverted local field evaluation. -/
def inversionTest (f : TestFn)
    (hf : tsupport (f : ℂ → ℝ) ⊆ inversionChart) : TestFn where
  toFun := inversionTestFunction f
  contDiff' := inversionTestFunction_contDiff hf
  hasCompactSupport' := inversionTestFunction_hasCompactSupport hf
  tsupport_subset' := Set.subset_univ _

/-- A compact density supported away from zero admits a smooth mask equal to one on its support
and identically zero near zero. -/
theorem exists_inversion_test_mask (hcompact : HasCompactSupport g) (hU : tsupport g ⊆ inversionChart) :
    ∃ a : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧
      (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧
      (∀ x ∈ tsupport g, a x = 1) ∧ tsupport a ⊆ inversionChart := by
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (hcompact.isClosed.isOpen_compl.mem_nhds (by tauto))
  let b : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let a (x : ℂ) := 1 - b x
  refine ⟨a, contDiff_const.sub b.contDiff, ?_, ?_, ?_⟩
  · intro x
    exact ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩
  · intro x hx
    have hout : x ∉ closedBall (0 : ℂ) (δ / 2) := by
      intro hxball
      have hxδ : x ∈ ball _ δ :=
        closedBall_subset_ball (by linarith) hxball
      grind
    grind [image_eq_zero_of_notMem_tsupport, b.tsupport_eq]
  · intro x hx hx0
    have := (show tsupport a ⊆ (ball _ (δ / 4))ᶜ by
        apply closure_minimal
        · intro x hx hxball
          have hb  := b.one_of_mem_closedBall (ball_subset_closedBall hxball)
          exact hx (by grind)
        simp) hx
    simp_all

/-- The annular circle-density approximants stay within twice the circle radius of its center.
-/
theorem tsupport_circleAnnularDensity_subset_centered (r : ℝ) (n : ℕ) :
    tsupport (circleAnnularDensity x r n) ⊆ closedBall x (2 * Real.exp (-r)) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hb := DOZZ.annularProbabilityDensity_radius_bound n (fun hzero => hz (by grind [circleAnnularDensity]) : DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x)) ≠ 0)
  have hi : 1 / ((n : ℝ) + 2) ≤ 1 :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_eq one_div_one
  have hscale : ‖(Real.exp (-r))⁻¹ • (z - x)‖ ≤ 2 := by
    grind
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hscale
  have hmul := mul_le_mul_of_nonneg_left hscale (Real.exp_pos (-r)).le
  simp_all [← mul_assoc, dist_eq_norm, mul_comm]

/-- Multiplying a sequence converging in measure by a finite random scalar on an independent
product space preserves convergence in measure. The proof truncates the scalar and controls its
tail using continuity from above for a finite measure. -/
theorem tendstoInMeasure_mul_snd_of_tendstoInMeasure {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (W : Ω' → ℝ) (hW : Measurable W) (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure (P.prod Q) (fun n p => W p.2 * f n p.1)
      atTop (fun p => W p.2 * g p.1) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let T (n : ℕ) := {w | (n : ℝ) < |W w|}
  have hTmeas n : MeasurableSet (T n) := by
    measurability
  have hTanti : Antitone T := by
    intro n m hnm w hw
    change _ < _ at hw
    exact lt_of_le_of_lt (by gcongr) hw
  have hTinter : (⋂ n, T n) = ∅ := by
    ext w
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hw
    obtain ⟨n, hn⟩ := exists_nat_gt (|W w|)
    have hwn := hw n
    grind
  have hTlimit : Tendsto (fun n => Q (T n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := Q) (s := T)
      (fun n => (hTmeas n).nullMeasurableSet) hTanti (by simp)
    change Tendsto (fun n => Q _) atTop _ at h
    simp_all
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hTlimit) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  let K  := (N₁ : ℝ) + 1
  have hK : 0 < K := by positivity
  have hKtail : Q {w | K < |W w|} ≤ δ / 2 := by
    have h := hN₁ (N₁ + 1) (by omega)
    grind
  obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.mp ((tendstoInMeasure_iff_norm.mp hfg) (ε / K) (by positivity))) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  refine ⟨N₂, fun n hn => ?_⟩
  let B  := {ω | ε / K ≤ ‖f n ω - g ω‖}
  let bad : Set (Ω × Ω') := {p | ε ≤ ‖W p.2 * f n p.1 - W p.2 * g p.1‖}
  have hsubset : bad ⊆ (Set.univ ×ˢ {w | K < |W w|}) ∪ (B ×ˢ Set.univ) := by
    intro p hp
    by_contra hnot
    have hnotT : ¬ K < |W p.2| := by
      grind
    have hnotB : ¬ ε / K ≤ ‖f n p.1 - g p.1‖ := by
      grind
    have hW  := le_of_not_gt hnotT
    have hdiff  := lt_of_not_ge hnotB
    have hmul : _ * ‖_ - g p.1‖ < ε := ((mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hdiff hK)).trans_eq (by field_simp)
    change ε ≤ _ at hp
    have hfactor : W p.2 * f n p.1 - W p.2 * g p.1 =
        W p.2 * (f n p.1 - g p.1) := by ring
    rw [hfactor, Real.norm_eq_abs, abs_mul] at hp
    have hmul' : |W p.2| * |f n p.1 - g p.1| < ε := by
      assumption
    grind
  calc
    _ ≤ Q {w | K < |W w|} + P B := (measure_mono hsubset).trans ((measure_union_le _ _).trans_eq (by simp))
    _ ≤ δ := (add_le_add hKtail (hN₂ n hn)).trans_eq (ENNReal.add_halves δ)

end DOZZ.Proofs
