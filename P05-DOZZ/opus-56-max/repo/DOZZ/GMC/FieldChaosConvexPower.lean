module
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.GMC.FieldChaosNegativePower
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.FiniteGaussianProduct
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.KahaneFiniteAffineMax
public import DOZZ.GMC.KahaneAffineSoftMaxBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Semicontinuity.Lindelof
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω ΩX ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace Ω] [MeasurableSpace ΩY]
  [MeasurableSpace S] [Fintype κ] {PX : Measure ΩX} [Nonempty κ] {PY : Measure ΩY} {P : Measure Ω}
  {f : ℕ → Ω → ℝ} {Ψ : ΩY → S → ℝ} {g : Ω → ℝ} {Φ : Ω → S → ℝ} (ν : Measure S)
  (hΦ : DOZZ.IsCenteredGaussianField P Φ) {x : ℝ} (hg : Integrable g P) (h : S → ℝ≥0) (n : ℕ)
  (hh : Measurable h) (γ : ℝ)

include hg in
/-- Scheffé's argument for nonnegative real masses, on an arbitrary measure space. -/
theorem nonneg_integral_abs_sub_tendsto_zero (hf : ∀ n, Integrable (f n) P) (hfn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ f n ω) (hgn : ∀ᵐ ω ∂P, 0 ≤ g ω) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) (hmean : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P))) :
    Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hminInt n  :=
    hg.mono ((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable (by
      filter_upwards [hfn n, hgn] with ω hfω hgω
      simp [abs_of_nonneg (le_min hfω hgω), abs_of_nonneg hgω])
  have heq n :  ∫ ω, |f n ω - g ω| ∂P  =
       ∫ ω, f n ω ∂P  +  ∫ ω, g ω ∂P  - 2 *  ∫ ω, min (f n ω) (g ω) ∂P  := by
    rw [show (fun ω => |f n ω - g ω|) =
         fun ω => f n ω + g ω - 2 * min (f n ω) (g ω)  by grind, integral_sub 
      (g := fun ω => 2 * min _ _)
      (by fun_prop) (by fun_prop),
      integral_add (hf n) hg, integral_const_mul]
  simp_rw [heq]
  convert (hmean.add tendsto_const_nhds).sub ((show Tendsto (fun n => ∫ ω, min (f n ω) (g ω) ∂P) atTop
      _ by
      apply tendsto_integral_of_dominated_convergence g
      · fun_prop
      · assumption
      · intro n
        filter_upwards [hfn n, hgn] with ω hfω hgω
        simp [abs_of_nonneg (le_min hfω hgω)]
      · filter_upwards [hlim] with ω hω
        simpa using hω.min (tendsto_const_nhds (x := g ω))).const_mul 2) using 1; ring_nf

/-- Every finite spatial sample average is integrable. -/
theorem spatial_empirical_average_integrable [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {f : Ω → S → ℝ} (hf : Integrable (fun p : Ω × S => f p.1 p.2) (P.prod ν)) :
    Integrable (fun p : Ω × (ℕ → S) =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val))
      (P.prod (Measure.infinitePi (fun _ : ℕ => ν))) :=
  (integrable_finsetSum Finset.univ fun i _ =>
    ((MeasurePreserving.id P).prod ⟨measurable_pi_apply i.val, Measure.infinitePi_map_eval (fun _  => ν) i.val⟩).integrable_comp_of_integrable hf ).const_mul _

/-- Joint integrability upgrades the spatial strong law to convergence in mean on the product
of the field probability space and the independent spatial sampling space. -/
theorem spatial_empirical_average_L1 [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {f : Ω → S → ℝ} (hjoint : Measurable (fun p : Ω × S => f p.1 p.2)) (hf : Integrable (fun p : Ω × S => f p.1 p.2) (P.prod ν)) (hnonneg : ∀ ω x, 0 ≤ f ω x) :
    let Q := Measure.infinitePi (fun _ : ℕ => ν)
    Tendsto (fun n : ℕ => ∫ p : Ω × (ℕ → S),
      |(n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val) - ∫ x, f p.1 x ∂ν|
      ∂(P.prod Q)) atTop (𝓝 0) := by
  classical
  let Q := Measure.infinitePi fun _ : ℕ => ν
  let μ := P.prod Q
  let avg : ℕ → Ω × (ℕ → S) → ℝ :=
    fun n p => (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val)
  let g (p : Ω × (ℕ → S)) := ∫ x, f p.1 x ∂ν
  have heval i : MeasurePreserving _ Q ν :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval ..⟩
  have hmap i  :=
    (MeasurePreserving.id P).prod (heval i)
  have hterm i : Integrable (fun p : _ => f p.1 (p.2 i)) μ :=
    (hmap i).integrable_comp_of_integrable hf
  have htermMean i : (∫ p , f p.1 (p.2 i) ∂μ) =
      ∫ p , f p.1 p.2 ∂(P.prod ν) := by
    rw [← (hmap i).map_eq] at hf ⊢
    exact (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
  have havg n : Integrable (avg n) μ :=
    (integrable_finsetSum Finset.univ fun i _ => hterm i.val).const_mul _
  have hg  := hf.integral_prod_left.comp_fst Q
  exact nonneg_integral_abs_sub_tendsto_zero (P := μ) (f := avg) (g := g) hg havg (fun n => ae_of_all _ fun p => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hnonneg ..)) (ae_of_all _ fun p => integral_nonneg fun x => hnonneg ..) (by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · exact ae_empirical_average_tendsto (P := P) (ν := ν) (f := f) hjoint hf.prod_right_ae
      · apply measurableSet_tendsto_fun 
        · fun_prop
        · exact hjoint.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hterm i.val]
      simp_rw [htermMean]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, show (∫ p, g p ∂μ) = ∫ p , f p.1 p.2 ∂(P.prod ν) by
          rw [integral_prod g hg]
          simp only [g, integral_const, probReal_univ, one_smul]
          exact (integral_prod _ hf).symm])

def fieldWickDensity {Ω S : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (h : S → ℝ≥0) (γ : ℝ) (ω : Ω) (x : S) : ℝ :=
  (h x : ℝ) * Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
    DOZZ.gaussianVariance P (fun ω => Φ ω x))

include hΦ hh

/-- The spatial Wick density is jointly measurable. -/
theorem fieldWickDensity_measurable :
    Measurable  fun p : Ω × S => fieldWickDensity P Φ h γ p.1 p.2  := ((measurable_coe_nnreal_real.comp hh).comp measurable_snd).mul
                                                                  (Real.measurable_exp.comp ((measurable_const.mul hΦ.1).sub
                                                                    (measurable_const.mul
                                                                      ((centeredGaussianField_variance_measurable Φ hΦ).comp measurable_snd))))

/-- Wick normalization gives joint integrability and the exact spatial mean. -/
theorem fieldWickDensity_integrable_mean [Nonempty S] (ν : FiniteMeasure S) (hhb : ∃ c , ∀ x, h x ≤ c) :
    Integrable (fun p  => fieldWickDensity P Φ h γ p.1 p.2)
      (P.prod ν.normalize) ∧
     ∫ p , fieldWickDensity P Φ h γ p.1 p.2
      ∂ P.prod ν.normalize   = ∫ x, (h x : ℝ) ∂ν.normalize := by
  have  := (hΦ.2 0 Fin.elim0).1
  have hpoint x : Integrable (fun ω => fieldWickDensity P Φ h γ ω x) P ∧
      (∫ ω, fieldWickDensity P Φ h γ ω x ∂P) = (h x) := by
    have hw := wick_exponential_integrable_expectation (hΦ.2 1 fun _ => x) (0 : Fin 1) γ
    constructor
    · exact hw.1.const_mul _
    · change (∫ ω, _ * _ ∂P) = _
      simp [integral_const_mul, hw.2]
  have hnorm x : (∫ ω, ‖fieldWickDensity P Φ h γ ω x‖ ∂P) = (h x) := by
    simp_all [fieldWickDensity]
  have hint : Integrable (fun p  => fieldWickDensity P Φ h γ p.1 p.2)
      (P.prod ν.normalize) := by
    apply (integrable_prod_iff' (fieldWickDensity_measurable hΦ h hh γ).aestronglyMeasurable).2
    constructor
    · simp_all
    · simp_rw [hnorm]
      exact centeredGaussianField_bounded_weight_integrable ν h hh hhb
  grind [integral_prod_symm]

omit hΦ hh

include hg in
/-- Convergence in mean of real masses implies convergence of affine-max expectations. -/
theorem affineMax_integral_tendsto_of_L1 [IsFiniteMeasure P] (hf : ∀ n, Integrable (f n) P) (hL1 : Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0)) (a b : κ → ℝ) :
    Tendsto (fun n => ∫ ω, affineMax a b (f n ω) ∂P) atTop
      (𝓝 (∫ ω, affineMax a b (g ω) ∂P)) := by
  obtain ⟨C, hC, hbound⟩ := (show ∃ C , 0 ≤ C ∧ ∀ x y, |affineMax a b x - affineMax a b y| ≤ C * |x - y| by
      classical
      let C := ∑ i : κ, |a i|
      have ha i : _ ≤ C :=
        Finset.single_le_sum  (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hbound x y : affineMax a b x ≤ affineMax a b y + C * |x - y| := by
        apply Finset.sup'_le
        intro i hi
        have hline := affineMax_le y a b i
        have hdiff : _ * (x - y) ≤ C * |x - y| :=
          (le_abs_self _).trans (by rw [abs_mul]; bound)
        linarith
      refine ⟨C, by positivity, fun x y => ?_⟩
      rw [abs_le]
      have hyx := hbound y x
      grind)
  have hI n := affineMax_comp_integrable (hf n) a b
  have hJ := affineMax_comp_integrable hg a b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using hL1.const_mul C)
  rw [← integral_sub (hI n) hJ]
  exact ((norm_integral_le_integral_norm _).trans (integral_mono (by fun_prop) (by fun_prop)
fun ω => by bound)).trans_eq (integral_const_mul ..)

include hh in
/-- Spatial sampling transfers the finite affine-max Kahane comparison to normalized field
masses. Joint integrability ensures convergence in mean of the sampled masses. -/
theorem kahane_field_normalized_affine_max [Nonempty S] {Φ : ΩX → S → ℝ} (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ) {ν : FiniteMeasure S} (hν : ν ≠ 0) (hhb : ∃ c , ∀ x, h x ≤ c) (a b : κ → ℝ) (hcov : ∀ᵐ q ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω q.1) (fun ω => Φ ω q.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω q.1) (fun ω => Ψ ω q.2)) (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    (∫ ω, affineMax a b (∫ x, fieldWickDensity PX Φ h γ ω x
      ∂ν.normalize) ∂PX) ≤
      ∫ ω, affineMax a b (∫ x, fieldWickDensity PY Ψ h γ ω x
        ∂ν.normalize) ∂PY := by
  classical
  have  := (hΦ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  have  := (hΨ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  let ρ : Measure S := ν.normalize
  let Q := Measure.infinitePi fun _ : ℕ => ρ
  let fX := fieldWickDensity PX Φ h γ
  let fY := fieldWickDensity PY Ψ h γ
  let mX (ω : ΩX) := ∫ x, fX ω x ∂ρ
  let mY (ω : ΩY) := ∫ x, fY ω x ∂ρ
  let avgX : ℕ → ΩX × (ℕ → S) → ℝ :=
    fun n p => (n : ℝ)⁻¹ * ∑ i : Fin n, fX p.1 (p.2 i.val)
  let avgY : ℕ → ΩY × (ℕ → S) → ℝ :=
    fun n p => (n : ℝ)⁻¹ * ∑ i : Fin n, fY p.1 (p.2 i.val)
  have hfX := (fieldWickDensity_integrable_mean   hΦ h hh γ ν hhb).1
  have hfY := (fieldWickDensity_integrable_mean   hΨ h hh γ ν hhb).1
  have hmY : Integrable mY PY := hfY.integral_prod_left
  have havgX n : Integrable (avgX n) (PX.prod Q) :=
    spatial_empirical_average_integrable (P := PX) (f := fX) ρ n hfX
  have havgY n : Integrable (avgY n) (PY.prod Q) :=
    spatial_empirical_average_integrable (P := PY) (f := fY) ρ n hfY
  have hIX n := affineMax_comp_integrable (havgX n) a b
  have hIY n := affineMax_comp_integrable (havgY n) a b
  have hformulaX n ω u :
      DOZZ.finiteChaosMass PX (fun ω (i : Fin n) => Φ ω (u i.val))
        (fun i => (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω = avgX n (ω, u) := by
    grind [DOZZ.finiteChaosMass, fieldWickDensity, Finset.mul_sum]
  have hformulaY n ω u :
      DOZZ.finiteChaosMass PY (fun ω (i : Fin n) => Ψ ω (u i.val))
        (fun i => (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω = avgY n (ω, u) := by
    grind [DOZZ.finiteChaosMass, fieldWickDensity, Finset.mul_sum]
  have horder n : (∫ p, affineMax a b (avgX n p) ∂(PX.prod Q)) ≤
      ∫ p, affineMax a b (avgY n p) ∂(PY.prod Q) := by
    rw [integral_prod_symm _ (hIX n), integral_prod_symm _ (hIY n)]
    apply integral_mono_ae (hIX n).integral_prod_right (hIY n).integral_prod_right
    filter_upwards [centeredGaussianField_covariance_order_samples (PX := PX) (PY := PY) (Φ := Φ) (Ψ := Ψ) ν hΨ hν hΦ hcov hdiag n] with u hu
    have hc := kahane_finite_affine_max (PX := PX) (PY := PY) (fun i => (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) (hΦ.2 n _) (hΨ.2 n _) γ (fun i => mul_nonneg (by positivity) (NNReal.coe_nonneg _)) a b hu
    simp_all
  have hlimit := le_of_tendsto_of_tendsto (affineMax_integral_tendsto_of_L1   (hfX.integral_prod_left.comp_fst Q) havgX (spatial_empirical_average_L1   ρ (fieldWickDensity_measurable   hΦ h hh γ) hfX fun ω x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)) a b) (affineMax_integral_tendsto_of_L1  (hmY.comp_fst Q) havgY (spatial_empirical_average_L1   ρ (fieldWickDensity_measurable   hΨ h hh γ) hfY fun ω x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)) a b) (Eventually.of_forall horder)
  have hprodX : (∫ p , affineMax a b (mX p.1) ∂(PX.prod Q)) =
      ∫ ω, affineMax a b (mX ω) ∂PX := by
    rw [integral_prod _ ((affineMax_comp_integrable (P := PX) (m := mX) hfX.integral_prod_left ..).comp_fst Q)]
    simp
  have hprodY : (∫ p , affineMax a b (mY p.1) ∂(PY.prod Q)) =
      ∫ ω, affineMax a b (mY ω) ∂PY := by
    rw [integral_prod _ ((affineMax_comp_integrable   hmY ..).comp_fst Q)]
    simp
  linarith

/-- The maximum of the first `n+1` supporting affine functions. -/
def initialAffineMax (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  affineMax (fun i : Fin (n + 1) => a i.val) (fun i : Fin (n + 1) => b i.val) x

theorem initialAffineMax_mono (a b : ℕ → ℝ) :
    Monotone  fun n => initialAffineMax a b n x  := by
  classical
  intro n m hnm
  refine Finset.sup'_le Finset.univ_nonempty _ ?_
  intro i hi
  let j : Fin (m + 1) := ⟨i.val, by omega⟩
  exact affineMax_le x (fun i  => a i.val) (fun i  => b i.val) j

theorem initialAffineMax_zero_le (a b : ℕ → ℝ) :
    a 0 * x + b 0 ≤ initialAffineMax a b n x :=
  affineMax_le x (fun i : Fin (n + 1) => a i.val) (fun i : Fin (n + 1) => b i.val) 0

theorem initialAffineMax_tendsto {a b : ℕ → ℝ} {z : ℝ} (hle : ∀ n, a n * x + b n ≤ z) (hsup : (⨆ n, a n * x + b n) = z) :
    Tendsto (fun n => initialAffineMax a b n x) atTop (𝓝 z) := by
  classical
  have hHle n : initialAffineMax a b n x ≤ z := by
    unfold initialAffineMax affineMax
    simp_all
  have hbdd : BddAbove (range _) :=
    ⟨z, fun y ⟨n, hn⟩ => hn ▸ hHle n⟩
  simpa only [show  ⨆ n, initialAffineMax ..  = z by
      apply le_antisymm (ciSup_le hHle)
      rw [← hsup]
      apply ciSup_le
      intro n
      exact (affineMax_le x _ _ ⟨n, by omega⟩).trans (le_ciSup hbdd n)] using tendsto_atTop_ciSup (initialAffineMax_mono  ..) hbdd

/-- On positive integrable masses of equal mean, affine-maximum order implies comparison and
integrability for every convex test whose expectation on the larger side is integrable. -/
theorem convex_comparison_of_affine_max_order [IsProbabilityMeasure PX] [IsProbabilityMeasure PY] {MX : ΩX → ℝ} {MY : ΩY → ℝ} (hMX : Integrable MX PX) (hMY : Integrable MY PY) (hMXpos : ∀ᵐ ω ∂PX, 0 < MX ω) (hMYpos : ∀ᵐ ω ∂PY, 0 < MY ω) (hmean : (∫ ω, MX ω ∂PX) = ∫ ω, MY ω ∂PY) (horder : ∀ n (a b : Fin (n + 1) → ℝ),
      (∫ ω, affineMax a b (MX ω) ∂PX) ≤ ∫ ω, affineMax a b (MY ω) ∂PY) {F : ℝ → ℝ} (hF : Measurable F) (hconvex : ConvexOn ℝ (Ioi 0) F) (hIY : Integrable (fun ω => F (MY ω)) PY) :
    Integrable (fun ω => F (MX ω)) PX ∧
      (∫ ω, F (MX ω) ∂PX) ≤ ∫ ω, F (MY ω) ∂PY := by
  classical
  obtain ⟨a, b, hle, hsup⟩ := (show ∃ (a b : ℕ → ℝ), (∀ n x, 0 < x → a n * x + b n ≤ F x) ∧ ∀ x, 0 < x → (⨆ n, a n * x + b n) = F x by
      classical
      let S := Ioi (0 : ℝ)
      let G (x : S) := F x.val
      let L (r x : ℝ) := F r + derivWithin F (Ioi r) r * (x - r)
      let A : Set (S → ℝ) := {f | ∃ r , 0 < r ∧ f = fun x => L r x.val}
      have hAupper : G ∈ upperBounds A := by
        intro f hf x
        obtain ⟨r, hr, rfl⟩ := hf
        rcases lt_trichotomy r x.val with hlt | heq | hgt
        · have h := hconvex.rightDeriv_le_slope_of_mem_interior (by simp_all) x.property hlt
          rw [slope_def_field] at h
          have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
          linarith
        · grind
        · have h := (hconvex.slope_le_leftDeriv_of_mem_interior x.property (by simp_all) hgt).trans
            (hconvex.leftDeriv_le_rightDeriv_of_mem_interior (by simp_all))
          rw [slope_def_field] at h
          have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp h
          linarith
      have hAlub : IsLUB A G := by
        refine ⟨hAupper, ?_⟩
        intro g hg x
        have h := hg  ⟨x.val, x.property, rfl⟩  x
        linarith
      have hAcont : ∀ f ∈ A, LowerSemicontinuous f := by
        intro f hf
        obtain ⟨r, hr, rfl⟩ := hf
        have h : Continuous  fun x : S => L r x.val  := by fun_prop
        exact h.lowerSemicontinuous
      obtain ⟨A', hsub, hcount, hlub⟩ := exists_countable_lowerSemicontinuous_isLUB hAcont hAlub
      have hnonempty : A'.Nonempty := by
        by_contra hempty
        have heq  := Set.not_nonempty_iff_eq_empty.mp hempty
        simp_all
      obtain ⟨f, hf⟩ := hcount.exists_eq_range hnonempty
      have hrep n  :=
        hsub (hf ▸ mem_range_self n)
      choose r hr hfr using hrep
      let a (n : ℕ) := derivWithin F (Ioi (r n)) (r n)
      let b (n : ℕ) := F (r n) - a n * r n
      have hline n x : f n x = a n * x.val + b n := by
        grind
      have hsup :  ⨆ n, f n  = G := by
        rw [← sSup_range, ← hf]
        exact hlub.csSup_eq hnonempty
      refine ⟨a, b, ?_, ?_⟩
      · intro n x hx
        rw [← hline n ⟨x, hx⟩]
        bound
      · intro x hx
        have h := congrFun hsup ⟨x, hx⟩
        grind [iSup_apply])
  let LX (ω : ΩX) := a 0 * MX ω + b 0
  let LY (ω : ΩY) := a 0 * MY ω + b 0
  have hLX : Integrable LX PX := (hMX.const_mul _).add (integrable_const _)
  have hLY : Integrable LY PY := (hMY.const_mul _).add (integrable_const _)
  have hLeq : (∫ ω, LX ω ∂PX) = ∫ ω, LY ω ∂PY := by
    rw [integral_add (hMX.const_mul _) (integrable_const _),
      integral_add (hMY.const_mul _) (integrable_const _), integral_const_mul,
      integral_const_mul, hmean]
    simp
  let GX : ℕ → ΩX → ℝ := fun n ω => initialAffineMax a b n (MX ω) - LX ω
  let GY : ℕ → ΩY → ℝ := fun n ω => initialAffineMax a b n (MY ω) - LY ω
  let GXlim (ω : ΩX) := F (MX ω) - LX ω
  let GYlim (ω : ΩY) := F (MY ω) - LY ω
  have hGXint n : Integrable (GX n) PX :=
    (affineMax_comp_integrable hMX _ _).sub hLX
  have hGYint n : Integrable (GY n) PY :=
    (affineMax_comp_integrable hMY _ _).sub hLY
  have hGXnonneg n ω : 0 ≤ GX n ω :=
    sub_nonneg.mpr (initialAffineMax_zero_le n a b)
  have hGYnonneg n ω : 0 ≤ GY n ω :=
    sub_nonneg.mpr (initialAffineMax_zero_le n a b)
  have hGXlimnonneg : 0 ≤ᵐ[PX] GXlim := by
    filter_upwards [hMXpos] with ω hω
    apply sub_nonneg.mpr <;> grind
  have hGYlimnonneg : 0 ≤ᵐ[PY] GYlim := by
    filter_upwards [hMYpos] with ω hω
    apply sub_nonneg.mpr <;> grind
  have hGYlimint : Integrable GYlim PY := hIY.sub hLY
  have hGXorder n : (∫ ω, GX n ω ∂PX) ≤ ∫ ω, GY n ω ∂PY := by
    have h := horder n (fun i => a i.val) fun i => b i.val
    change (∫ ω, initialAffineMax a b n _ ∂PX) ≤
      ∫ ω, initialAffineMax a b n _ ∂PY at h
    rw [integral_sub, integral_sub]
    · linarith
    · exact affineMax_comp_integrable hMY _ _
    · assumption
    · exact affineMax_comp_integrable hMX _ _
    assumption
  have hGXlinorder n : (∫⁻ ω, ENNReal.ofReal _ ∂PX) ≤
      ∫⁻ ω, ENNReal.ofReal (GYlim ω) ∂PY := ((ofReal_integral_eq_lintegral_ofReal (hGXint n) (ae_of_all _ (hGXnonneg n))).symm.trans_le (ENNReal.ofReal_le_ofReal (hGXorder n))).trans ((ofReal_integral_eq_lintegral_ofReal (hGYint n) (ae_of_all _ (hGYnonneg n))).trans_le (by
                                         apply lintegral_mono_ae
                                         filter_upwards [hMYpos] with ω hω
                                         apply ENNReal.ofReal_le_ofReal
                                         apply sub_le_sub_right
                                         unfold initialAffineMax affineMax
                                         simp_all))
  have hL  :=
    le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hGXint n).aemeasurable.ennreal_ofReal) (by
        filter_upwards [] with ω n m hnm
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (initialAffineMax_mono a b hnm) _)) (by
        filter_upwards [hMXpos] with ω hω
        exact ENNReal.tendsto_ofReal ((initialAffineMax_tendsto (fun n => hle n _ hω) (hsup _ hω)).sub_const _))) (Filter.Eventually.of_forall hGXlinorder)
  have hGXlimint : Integrable GXlim PX := by
    refine ⟨((hF.comp_aemeasurable hMX.aemeasurable).sub hLX.aemeasurable).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal hGXlimnonneg).mpr
    exact hL.trans_lt ((hasFiniteIntegral_iff_ofReal hGYlimnonneg).mp hGYlimint.hasFiniteIntegral)
  have hIX : Integrable (fun ω => F (MX ω)) PX := by
    apply (hGXlimint.add hLX).congr
    filter_upwards [] with ω
    exact sub_add_cancel _ _
  refine ⟨hIX, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGXlimint hGXlimnonneg,
    ← ofReal_integral_eq_lintegral_ofReal hGYlimint hGYlimnonneg] at hL
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  grind [ENNReal.toReal_ofReal, integral_nonneg_of_ae, integral_sub]


theorem convexOn_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) : ConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ p := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have h' := convexOn_exp.2 (mem_univ (Real.log x * p)) (mem_univ (Real.log y * p)) ha hb hab
  have hxy := convex_Ioi (0 : ℝ) hx hy ha hb hab
  simp only [smul_eq_mul, mem_Ioi, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy] at *
  rw [Real.rpow_def_of_pos hxy]
  exact (Real.exp_le_exp.2 (by nlinarith)).trans h'

include hΦ hh in
/-- The mass of a field chaos has an integrable, positive real representative with the exact mean. -/
theorem fieldChaosMass_real_spec [Nonempty S] {ν : FiniteMeasure S} (hν : ν ≠ 0) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (hw : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S)) :
    let m := fun ω => (ν.mass : ℝ) * ∫ x, fieldWickDensity P Φ h γ ω x ∂(ν.normalize : Measure S)
    Integrable m P ∧ (∀ᵐ ω ∂P, 0 < m ω ∧ fieldChaosMass P Φ ν h γ ω = ENNReal.ofReal (m ω)) ∧
      ∫ ω, m ω ∂P = ν.mass * ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S) := by
  intro m
  have := (hΦ.2 0 Fin.elim0).1
  have hi := fieldWickDensity_integrable_mean hΦ h hh γ ν hhb
  refine ⟨hi.1.integral_prod_left.const_mul _, ?_, by
    rw [integral_const_mul, ← integral_prod _ hi.1, hi.2]⟩
  filter_upwards [centeredGaussianField_ae_integrable_weighted_wick Φ ν hΦ h hh hhb γ, centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral Φ ν hΦ hν h hh hhb γ hw] with ω hω hp
  rw [fieldChaosMass_eq_ofReal_normalized_integral Φ ν h ω γ hω] at hp ⊢
  exact ⟨ENNReal.ofReal_pos.1 hp, rfl⟩

include hh

variable {Φ₁ : ΩX → S → ℝ} (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (hΦ₁ : IsCenteredGaussianField PX Φ₁) (hΨ : IsCenteredGaussianField PY Ψ) [IsFiniteMeasure ν]
  (hcov : ∀ᵐ q ∂ν.prod ν, ∫ ω, Φ₁ ω q.1 * Φ₁ ω q.2 ∂PX ≤ ∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂PY)
  (hdiag : ∀ᵐ x ∂ν, ∫ ω, Φ₁ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY)

include hhb hΦ₁ hΨ hcov hdiag

/-- Kahane's convexity inequality for continuum field chaos, with the diagonal covariance condition
separate from the almost-everywhere off-diagonal condition. -/
theorem kahane_field_convex_order :
    ((∀ ω, fieldChaosMass PX Φ₁ ν h γ ω = 0) ∧ ∀ ω, fieldChaosMass PY Ψ ν h γ ω = 0) ∨
      ∃ (mX : ΩX → ℝ) (mY : ΩY → ℝ), Integrable mX PX ∧ Integrable mY PY ∧
        (∀ᵐ ω ∂PX, 0 < mX ω ∧ fieldChaosMass PX Φ₁ ν h γ ω = ENNReal.ofReal (mX ω)) ∧
        (∀ᵐ ω ∂PY, 0 < mY ω ∧ fieldChaosMass PY Ψ ν h γ ω = ENNReal.ofReal (mY ω)) ∧
        ∀ F : ℝ → ℝ, Measurable F → ConvexOn ℝ (Ioi 0) F → Integrable (fun ω => F (mY ω)) PY →
          Integrable (fun ω => F (mX ω)) PX ∧ ∫ ω, F (mX ω) ∂PX ≤ ∫ ω, F (mY ω) ∂PY := by
  have := (hΦ₁.2 0 Fin.elim0).1
  have := (hΨ.2 0 Fin.elim0).1
  by_cases hν : ν = 0
  · simp [fieldChaosMass, hν]
  have : Nonempty S := (nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hν)).to_type
  obtain ⟨ν, rfl⟩ : ∃ ν' : FiniteMeasure S, (ν' : Measure S) = ν := ⟨⟨ν, inferInstance⟩, rfl⟩
  have hν : ν ≠ 0 := by aesop
  by_cases hw : ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S) = 0
  · exact .inl ⟨centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral Φ₁ ν h hh hhb γ hw,
      centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral Ψ ν h hh hhb γ hw⟩
  have hw := (integral_nonneg fun _ => NNReal.coe_nonneg _).lt_of_ne' hw
  obtain ⟨hX, hX0, hXm⟩ := fieldChaosMass_real_spec hΦ₁ h hh γ hν hhb hw
  obtain ⟨hY, hY0, hYm⟩ := fieldChaosMass_real_spec hΨ h hh γ hν hhb hw
  refine .inr ⟨_, _, hX, hY, hX0, hY0, fun F hF hc => convex_comparison_of_affine_max_order hX hY (hX0.mono fun _ h => h.1) (hY0.mono fun _ h => h.1) (hXm.trans hYm.symm) (fun n a b => ?_) hF hc⟩
  have hscale x : affineMax (fun i => a i * ν.mass) b x = affineMax a b (ν.mass * x) := by
    unfold affineMax
    grind
  simpa only [hscale] using kahane_field_normalized_affine_max h hh γ hΦ₁ hΨ hν hhb (fun i => a i * ν.mass) b hcov (by
    simpa [gaussianVariance, gaussianCovariance, pow_two] using hdiag)

/-- Kahane's convexity inequality for nonnegative convex tests of the extended mass. -/
theorem kahane_field_convex_lintegral {F : ℝ → ℝ} (hF : Measurable F) (hc : ConvexOn ℝ (Ioi 0) F) {G : ℝ≥0∞ → ℝ≥0∞} (hG : ∀ x, 0 < x → 0 ≤ F x ∧ G (ENNReal.ofReal x) = ENNReal.ofReal (F x)) :
    ∫⁻ ω, G (fieldChaosMass PX Φ₁ ν h γ ω) ∂PX ≤ ∫⁻ ω, G (fieldChaosMass PY Ψ ν h γ ω) ∂PY := by
  have := (hΦ₁.2 0 Fin.elim0).1
  have := (hΨ.2 0 Fin.elim0).1
  obtain ⟨hX, hY⟩ | ⟨mX, mY, -, hY, hX0, hY0, H⟩ := kahane_field_convex_order ν h hh γ hhb hΦ₁ hΨ hcov hdiag
  · simp [hX, hY]
  have hX1 : ∀ᵐ ω ∂PX, 0 ≤ F (mX ω) := hX0.mono fun _ h => (hG _ h.1).1
  have hY1 : ∀ᵐ ω ∂PY, 0 ≤ F (mY ω) := hY0.mono fun _ h => (hG _ h.1).1
  rw [lintegral_congr_ae (hX0.mono fun ω h => (congrArg G h.2).trans (hG _ h.1).2),
    lintegral_congr_ae (hY0.mono fun ω h => (congrArg G h.2).trans (hG _ h.1).2)]
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (F (mY ω)) ∂PY = ∞
  · simp [htop]
  have hI : Integrable (fun ω => F (mY ω)) PY := ⟨(hF.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hY1).2 (lt_top_iff_ne_top.2 htop)⟩
  obtain ⟨hJ, hle⟩ := H F hF hc hI
  rw [← ofReal_integral_eq_lintegral_ofReal hJ hX1, ← ofReal_integral_eq_lintegral_ofReal hI hY1]
  exact ENNReal.ofReal_le_ofReal hle

/-- Kahane's inequality for convex powers. -/
theorem kahane_field_power_convex {p : ℝ} (hp : p ≤ 0 ∨ 1 ≤ p) :
    ∫⁻ ω, fieldChaosMass PX Φ₁ ν h γ ω ^ p ∂PX ≤ ∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY := by
  refine kahane_field_convex_lintegral ν h hh γ hhb hΦ₁ hΨ hcov hdiag (F := (· ^ p)) (G := (· ^ p)) (by fun_prop) ?_ fun x hx => ⟨by positivity, ENNReal.ofReal_rpow_of_pos hx⟩
  exact hp.elim convexOn_rpow_of_nonpos fun hp => (convexOn_rpow hp).subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- Kahane's inequality for concave powers. -/
theorem kahane_field_power_concave {p : ℝ} (hp : 0 < p ∧ p < 1) :
    ∫⁻ ω, fieldChaosMass PX Φ₁ ν h γ ω ^ p ∂PX ≥ ∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY := by
  have := (hΦ₁.2 0 Fin.elim0).1
  have := (hΨ.2 0 Fin.elim0).1
  obtain ⟨hX, hY⟩ | ⟨mX, mY, hX, hY, hX0, hY0, H⟩ := kahane_field_convex_order ν h hh γ hhb hΦ₁ hΨ hcov hdiag
  · simp [hX, hY]
  have hI : Integrable (fun ω => -mY ω ^ p) PY := by
    refine ((integrable_const 1).add hY).mono' (((by fun_prop : Measurable fun x : ℝ => -x ^ p).comp_aemeasurable hY.aemeasurable).aestronglyMeasurable) (hY0.mono fun ω h => ?_)
    have := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right h.1.le : 1 ≤ 1 + mY ω) hp.2.le
    have := Real.rpow_le_rpow h.1.le (by linarith : mY ω ≤ 1 + mY ω) hp.1.le
    simp_all [abs_of_pos, Real.rpow_pos_of_pos]
    linarith
  obtain ⟨hJ, hle⟩ := H (fun x => -x ^ p) (by fun_prop) ((Real.strictConcaveOn_rpow hp.1 hp.2).concaveOn.neg.subset Ioi_subset_Ici_self (convex_Ioi 0)) hI
  rw [lintegral_congr_ae (hX0.mono fun ω h => (congrArg (· ^ p) h.2).trans (ENNReal.ofReal_rpow_of_pos h.1)),
    lintegral_congr_ae (hY0.mono fun ω h => (congrArg (· ^ p) h.2).trans (ENNReal.ofReal_rpow_of_pos h.1)),
    ← ofReal_integral_eq_lintegral_ofReal (by simpa using hJ.neg) (hX0.mono fun _ h => Real.rpow_nonneg h.1.le p),
    ← ofReal_integral_eq_lintegral_ofReal (by simpa using hI.neg) (hY0.mono fun _ h => Real.rpow_nonneg h.1.le p)]
  exact ENNReal.ofReal_le_ofReal (by simpa [integral_neg] using hle)

/-- Kahane's inequality for Laplace transforms. -/
theorem kahane_field_laplace (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (fieldChaosMass PX Φ₁ ν h γ ω).toReal)) ∂PX ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (fieldChaosMass PY Ψ ν h γ ω).toReal)) ∂PY := by
  refine kahane_field_convex_lintegral ν h hh γ hhb hΦ₁ hΨ hcov hdiag (F := fun x => Real.exp (-s * x)) (G := fun m => ENNReal.ofReal (Real.exp (-s * m.toReal))) (by fun_prop) ?_ fun x hx => ⟨by positivity, by rw [ENNReal.toReal_ofReal hx.le]⟩
  exact (convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (-s))).subset (subset_univ _) (convex_Ioi 0)

omit hΦ₁ hΨ hcov hdiag

/-- Negative-power field comparison passes to limits in measure. -/
theorem kahane_limit_field_negative_power {q : ℝ} (hq : 0 < q) {Φ : ℝ → ΩX → S → ℝ} {Ψ : ℝ → ΩY → S → ℝ} (hΦ : ∀ r, IsCenteredGaussianField PX (Φ r)) (hΨ : ∀ r, IsCenteredGaussianField PY (Ψ r)) (hcov : ∀ r, ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ r ω xy.1 * Φ r ω xy.2 ∂PX ≤ ∫ ω, Ψ r ω xy.1 * Ψ r ω xy.2 ∂PY) (hdiag : ∀ r, ∀ᵐ x ∂ν,
      ∫ ω, Φ r ω x ^ 2 ∂PX ≤ ∫ ω, Ψ r ω x ^ 2 ∂PY) {ZX : ΩX → ℝ} {ZY : ΩY → ℝ} (hXconv : TendstoInMeasure PX
      (fun r ω => (fieldChaosMass PX (Φ r) ν h γ ω).toReal) atTop ZX) (hYconv : TendstoInMeasure PY
      (fun r ω => (fieldChaosMass PY (Ψ r) ν h γ ω).toReal) atTop ZY) :
    ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (ZX ω)) (-q) ∂PX ≤
      ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (ZY ω)) (-q) ∂PY := by
  have := ((hΦ 0).2 0 Fin.elim0).1
  have := ((hΨ 0).2 0 Fin.elim0).1
  have hMX r := (centeredGaussianField_fieldChaosMass_measurable _ (hΦ r) h hh γ ν).ennreal_toReal
  have hMY r := (centeredGaussianField_fieldChaosMass_measurable _ (hΨ r) h hh γ ν).ennreal_toReal
  obtain ⟨ns, hns, hX⟩ := (hXconv.comp tendsto_natCast_atTop_atTop).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hY⟩ := ((hYconv.comp tendsto_natCast_atTop_atTop).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε n : 0 < ε n := by positivity
  let g (n : ℕ) (x : ℝ) : ℝ≥0∞ := (ENNReal.ofReal x + ENNReal.ofReal (ε n)) ^ (-q)
  have hg n : Continuous (g n) := ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.add continuous_const)
  have ha {a b : ℝ≥0∞} (h : a ≤ b) : b ^ (-q) ≤ a ^ (-q) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow h hq.le
  have hb n x : g n x ≤ ENNReal.ofReal (ε n) ^ (-q) := ha le_add_self
  have ht n : ENNReal.ofReal (ε n) ^ (-q) ≠ ∞ := by simp [hε, ENNReal.rpow_eq_top_iff]
  refine le_trans (lintegral_mono fun ω => ?_) ((lintegral_liminf_le' fun n => (hg n).measurable.comp_aemeasurable (hXconv.aemeasurable fun r => (hMX r).aemeasurable)).trans (liminf_le_of_frequently_le' (Frequently.of_forall (f := atTop) fun n => le_trans ?_ (lintegral_mono fun ω => ha (le_self_add (b := ENNReal.ofReal (ε n)))))))
  · refine (Tendsto.liminf_eq ?_).ge
    have := (ENNReal.continuous_rpow_const (y := -q)).tendsto _ |>.comp (tendsto_const_nhds (x := ENNReal.ofReal (ZX ω)) |>.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat))
    simpa [g, ε, Function.comp_def] using this
  · refine le_of_tendsto_of_tendsto'
      (tendsto_lintegral_of_dominated_convergence _ (fun k => (hg n).measurable.comp (hMX (ns (ms k)))) (fun k => ae_of_all _ fun ω => hb n _) (by simp [ht]) (hX.mono fun ω h => ((hg n).tendsto _).comp (h.comp hms.tendsto_atTop)))
      (tendsto_lintegral_of_dominated_convergence _ (fun k => (hg n).measurable.comp (hMY (ns (ms k)))) (fun k => ae_of_all _ fun ω => hb n _) (by simp [ht]) (hY.mono fun ω h => ((hg n).tendsto _).comp h)) fun k => ?_
    refine kahane_field_convex_lintegral ν h hh γ hhb (hΦ _) (hΨ _) (hcov _) (hdiag _) (F := fun x => (x + ε n) ^ (-q)) (G := fun m => g n m.toReal) (by fun_prop) (((convexOn_rpow_of_nonpos (neg_nonpos.2 hq.le)).translate_left (ε n)).subset (fun x hx => ?_) (convex_Ioi 0)) fun x hx => ?_
    · exact add_pos (hε n) hx
    · have := hε n
      refine ⟨by positivity, ?_⟩
      simp only [g]
      rw [ENNReal.toReal_ofReal hx.le, ← ENNReal.ofReal_add hx.le this.le, ENNReal.ofReal_rpow_of_pos (by linarith)]

end DOZZ.Proofs
