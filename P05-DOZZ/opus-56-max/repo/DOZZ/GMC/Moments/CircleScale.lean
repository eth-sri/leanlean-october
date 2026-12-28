module

public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {c : ℝ}
  {Xc : Ω → ℂ → ℝ → ℝ} {x : ℂ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {a : ℂ}
  {r : ℝ} (y : ℂ) (hscale : 0 < c) (s : ℝ)

/-- Dilating a circle by a positive factor is the pushforward of its normalized arclength
measure. Logarithmic radius is shifted by the inverse dilation. -/
theorem circleMeasure_scale (hc : 0 < c) :
    circleMeasure (c * x) (s - Real.log c) =
      Measure.map (fun z : ℂ => c * z) (circleMeasure x s) := by
  let scale (z : ℂ) := c * z
  have hscale : Measurable scale := by fun_prop
  unfold circleMeasure
  rw [Measure.map_smul _ hscale.aemeasurable,
    Measure.map_map hscale (by fun_prop), ← show (fun θ : ℝ => circleMap (c * x) (Real.exp (-(s - Real.log c))) θ) =
        scale ∘ circleMap x _ by
      funext θ
      dsimp [scale]
      rw [circleMap, circleMap, show Real.exp _ = c * Real.exp (-s) by
          calc
            _ = Real.exp (Real.log c + -s) := by ring_nf
            _ = _ := (Real.exp_add ..).trans (by rw [Real.exp_log hc])]
      push_cast
      ring]

/-- The clipped logarithmic interaction of two circles gains `log c` under a common dilation.
The proof uses the pushforward formula for normalized arclength, so it also covers tangent and
intersecting circles without branch analysis of the closed potential series. -/
theorem circleLogPotential_scale (hc : 0 < c) :
    circleLogPotential ‖c * x - c * y‖₊
        ⟨Real.exp (-(r - Real.log c)), Real.exp_pos _⟩
        ⟨Real.exp (-(s - Real.log c)), Real.exp_pos _⟩ =
      Real.log c + circleLogPotential ‖x - y‖₊
        ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ := by
  let f (w : ℂ) := Real.log (max (Real.exp (-(s - Real.log c))) ‖w - c * y‖)
  let g (w : ℂ) := Real.log (max (Real.exp (-s)) ‖w - y‖)
  have hgcont : Continuous g := (continuous_const.max (by fun_prop)).log
                             fun _ => ne_of_gt (by positivity) 
  have hintegrand z : f (c * z) = Real.log c + g z := by
    dsimp [f, g]
    rw [show Real.exp _ = c * Real.exp (-s) by
        calc
          _ = Real.exp (Real.log c + -s) := by ring_nf
          _ = _ := (Real.exp_add ..).trans (by rw [Real.exp_log hc]), show ‖c * z - c * y‖ = c * ‖z - y‖ by
        simp [← mul_sub, abs_of_pos hc], ← mul_max_of_nonneg _ _ hc.le,
      Real.log_mul hc.ne' (by positivity)]
  calc
    _ =
      ∫ w, f w ∂circleMeasure (c * x) (r - Real.log c) := by
        grind [integral_logmax_circleMeasure_eq_closed]
    _ = ∫ z, f (c * z) ∂circleMeasure x r := by
        rw [circleMeasure_scale  r hc]
        apply integral_map <;> fun_prop
    _ = ∫ z,  Real.log c + g z  ∂circleMeasure x r := by
        grind
    _ = Real.log c + ∫ z, g z ∂circleMeasure x r := by
        let _ := circleMeasure_isProbability x r
        rw [integral_add (integrable_const _) (integrable_circleMeasure_of_circleIntegrable _ _ hgcont.measurable hgcont.continuousOn.circleIntegrable'), integral_const, probReal_univ, one_smul]
    _ = _ := by
        rw [integral_logmax_circleMeasure_eq_closed]

/-- The regular pinning potential vanishes when the entire averaging circle is in the unit
logarithmic chart. -/
theorem circleLogPotential_pin_eq_zero_of_inside (hinside : ‖x‖ + Real.exp (-r) ≤ 1) :
    circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 := by
  rw [← integral_log_normPlus_circleMeasure_eq_closed]
  have hzero : (fun w  => Real.log (normPlus w)) =ᵐ[circleMeasure x r] fun _ => 0 := by
    filter_upwards [ae_norm_sub_le_center_add_circleMeasure x 0 r] with w hw
    have hinside' : ‖x - 0‖ + Real.exp (-r) ≤ 1 := by simpa using hinside
    have hn : ‖w‖ ≤ 1 := by
      simpa using hw.trans hinside'
    simp [normPlus, max_eq_left hn]
  simp [integral_congr_ae hzero]

include hX hc hscale

/-- Translation does not affect the local logarithmic covariance, so the common-scalar
covariance shift also holds for an affine map `x ↦ a + c*x`. -/
theorem circleAverage_covariance_affine_scale (hx : ‖x‖ + Real.exp (-r) ≤ 1) (hy : ‖y‖ + Real.exp (-s) ≤ 1) (hax : ‖a + c * x‖ + Real.exp (-(r - Real.log c)) ≤ 1) (hay : ‖a + c * y‖ + Real.exp (-(s - Real.log c)) ≤ 1) :
    covariance (fun ω => Xc ω (a + c * x) (r - Real.log c))
        (fun ω => Xc ω (a + c * y) (s - Real.log c)) P =
      covariance (fun ω => Xc ω x r) (fun ω => Xc ω y s) P - Real.log c := by
  rw [circleAverage_covariance _ _ hX _ hc _,
    circleAverage_covariance x y hX r hc s, show  a + c * x  - (a + c * y) = c * x - c * y by ring, circleLogPotential_scale   y s hscale, circleLogPotential_pin_eq_zero_of_inside hax,
    circleLogPotential_pin_eq_zero_of_inside hay,
    circleLogPotential_pin_eq_zero_of_inside hx,
    circleLogPotential_pin_eq_zero_of_inside hy]
  ring

/-- Affine form of `circleAverage_scaled_fdd_law`, used for exact scaling of masses in disks
whose center is not the origin. -/
theorem circleAverage_affine_scaled_fdd_law {ι : Type*} [Fintype ι] [DecidableEq ι] (hc_le : c ≤ 1) {z : ι → ℂ} {r : ι → ℝ} (hbase : ∀ i, ‖z i‖ + Real.exp (-r i) ≤ 1) (hscaled : ∀ i, ‖a + c * z i‖ + Real.exp (-(r i - Real.log c)) ≤ 1) :
    Measure.map (fun ω i => Xc ω (a + c * z i) (r i - Real.log c)) P =
      Measure.map (fun p  => fun i => Xc p.1 (z i) (r i) + p.2)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hscale) hc_le)⟩)) := by
  let  := hX.1
  let v : ℝ≥0 := ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos (le_of_lt hscale) hc_le)⟩
  let G  := gaussianReal 0 v
  let A : ι → Ω → ℝ := fun i ω => Xc ω (z i) (r i)
  let T : Ω → ι → ℝ := fun ω i => Xc ω (a + c * z i) (r i - Real.log c)
  let B : Ω × ℝ → ι → ℝ := fun p i => A i p.1 + p.2
  have hB : IsCenteredJointlyGaussian (P.prod G) B := isCenteredJointlyGaussian_add_independent_scalar (by
                                                        simpa using circleAverage_finite_family_jointly_gaussian P X hX Xc hc
                                                          fun i => (z i, r i)) ⟨aemeasurable_id, Measure.map_id⟩
  have hTmean i : (∫ ω, T ω i ∂P) = 0 := (circleAverage_isGaussianProcess P X Xc hX hc).2 _ _
  have hBmean i  := coord_mean hB i
  have htargetCov i j :
      gaussianCovariance P (fun ω => T ω i) (fun ω => T ω j) =
        covariance (fun ω => T ω i) (fun ω => T ω j) P := by
    calc
      gaussianCovariance P (fun ω => T ω i) (fun ω => T ω j) =
          ∫ ω, T ω i * T ω j ∂P := rfl
      _ = covariance (fun ω => T ω i) (fun ω => T ω j) P := by
        symm
        simp only [ProbabilityTheory.covariance]
        simp_all
  have hshiftCov i j :
      gaussianCovariance (P.prod G) (fun p => B p i) (fun p => B p j) =
        covariance (fun p => B p i) (fun p => B p j) (P.prod G) := by
    calc
      gaussianCovariance (P.prod G) (fun p => B p i) (fun p => B p j) =
          ∫ p, B p i * B p j ∂(P.prod G) := rfl
      _ = covariance (fun p => B p i) (fun p => B p j) (P.prod G) := by
        symm
        simp only [ProbabilityTheory.covariance]
        simp_all
  have hproductCov i j :
      covariance (fun p  => A i p.1 + p.2)
          (fun p => A j p.1 + p.2) (P.prod G) = covariance (A i) (A j) P + v := by
    let Ai  := A i
    let Aj  := A j
    have hAi : MemLp Ai 2 P := hc.2.1 _ _
    have hAj : MemLp Aj 2 P := hc.2.1 _ _
    have hScalar : MemLp _ 2 G := memLp_id_gaussianReal 2
    let AiProd (p : Ω × ℝ) := Ai p.1
    let AjProd (p : Ω × ℝ) := Aj p.1
    let WProd (p : Ω × ℝ) := p.2
    have hAiProd : MemLp AiProd 2 _ := hAi.comp_fst G
    have hAjProd : MemLp AjProd 2 _ := hAj.comp_fst G
    have hWProd : MemLp WProd 2 _ := hScalar.comp_snd P
    have hBaseCov : covariance Ai Aj P = covariance AiProd AjProd (P.prod G) := by
      have hAiMap : AEStronglyMeasurable Ai ((P.prod G).map Prod.fst) := by
        rw [measurePreserving_fst.map_eq]
        exact hAi.aestronglyMeasurable
      have hAjMap : AEStronglyMeasurable Aj ((P.prod G).map Prod.fst) := by
        rw [measurePreserving_fst.map_eq]
        exact hAj.aestronglyMeasurable
      simpa using (covariance_map_fun hAiMap hAjMap measurable_fst.aemeasurable)
    have hNoiseCov : covariance WProd WProd (P.prod G) = v := by
      have hWMap : AEStronglyMeasurable id ((P.prod G).map Prod.snd) := by
        fun_prop
      have h := covariance_map_fun hWMap hWMap measurable_snd.aemeasurable
      rw [measurePreserving_snd.map_eq] at h
      exact (Eq.trans (h.symm) (covariance_self hScalar.aestronglyMeasurable.aemeasurable)).trans (by simp [G])
    have hcross₁ : covariance AiProd WProd _ = 0 :=
      covariance_fst_snd_prod hAi hScalar
    have hcross₂ : covariance WProd AjProd (P.prod G) = 0 := by
      rw [covariance_comm]
      exact covariance_fst_snd_prod hAj hScalar
    change covariance (AiProd + WProd) (AjProd + WProd) _ = _
    rw [covariance_add_left hAiProd hWProd (hAjProd.add hWProd),
      covariance_add_right hAiProd hAjProd hWProd,
      covariance_add_right hWProd hAjProd hWProd]
    grind
  have hcov i j  := ((htargetCov ..).trans (circleAverage_covariance_affine_scale hX hc _ hscale _ (hbase i) (hbase j) (hscaled i) (hscaled j))).trans (Eq.trans (by rfl) ((hproductCov ..).symm.trans (hshiftCov ..).symm))
  exact map_eq_of_centeredJointlyGaussian_of_covariance_eq (by
      simpa using circleAverage_finite_family_jointly_gaussian P X hX Xc hc
        fun i => (a + c * z i, r i - Real.log c)) hB hcov

end DOZZ.Proofs
