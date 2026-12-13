module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PairGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ABPAbstract
public import HypoellipticAleksandrov.LinearAlgebra.LoewnerEntryBound
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Null-set replacement of time--velocity coefficients -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.Elementwise

section
variable {d : ℕ}

/-- Replace only matrices violating the source ellipticity bounds. -/
def borelEllipticRepresentative (lam Lam : ℝ) (A : CoefficientField d) :
    CoefficientField d := by
  classical
  exact fun t v => if lam • (1 : PDE.Mat d) ≤ A t v ∧ A t v ≤ Lam • (1 : PDE.Mat d)
  then A t v else lam • (1 : PDE.Mat d)

/-- The matrix bridge uses precisely the inherited finite-product supremum norm. -/
@[instance_reducible] def borelMatrixContinuousENorm :
    ContinuousENorm (PDE.Mat d) :=
  inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))

end

attribute [local instance] borelMatrixContinuousENorm

/-- Global ellipticity provides the local integrability required for convolution. -/
theorem borel_coefficient_locallyIntegrable {d} {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : CoefficientField d)
    (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A) :
    LocallyIntegrable (coefficientAt A) volume := by
  let : ContinuousENorm (PDE.Mat d) :=
    inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))
  let : TopologicalSpace.PseudoMetrizableSpace (PDE.Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (PDE.Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  change Measurable (coefficientAt A) at hBorel
  have hLam0 := hlam.le.trans hLam
  apply (locallyIntegrable_const Lam).mono hBorel.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg hLam0,Matrix.norm_le_iff hLam0]
  intro i j
  exact HypoellipticAleksandrov.abs_apply_le_of_loewner hlam (hlo z.1 z.2) (hhi z.1 z.2) i j

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Smooth time--velocity coefficients with unchanged Loewner bounds -/

namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Filter Set ContinuousLinearMap
open scoped MatrixOrder Matrix.Norms.Elementwise Convolution Topology

attribute [local instance] borelMatrixContinuousENorm

/-- Normalised convolution acts only in the time and velocity variables. -/
def borelSmoothCoefficient {d : ℕ} (φ : ContDiffBump (0 : ℝ × PDE.Vec d))
    (A : CoefficientField d) : CoefficientField d := fun t v =>
  (φ.normed volume ⋆[lsmul ℝ ℝ,volume] coefficientAt A) (t,v)

/-- Convolution preserves the exact source bounds while making the coefficient smooth. -/
theorem borelSmoothCoefficient_spec {d} {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : CoefficientField d)
    (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A)
    φ :
    IsSmoothCoefficient (borelSmoothCoefficient φ A) ∧
    IsSymmetricCoefficient (borelSmoothCoefficient φ A) ∧
    HasLowerEllipticity lam (borelSmoothCoefficient φ A) ∧
    HasUpperEllipticity Lam (borelSmoothCoefficient φ A) := by
  let : TopologicalSpace (PDE.Mat d) :=
    let M := Matrix.normedAddCommGroup (m := Fin d)
    M.toMetricSpace.toUniformSpace.toTopologicalSpace
  let : ContinuousENorm (PDE.Mat d) :=
    let M := Matrix.normedAddCommGroup
    M.toSeminormedAddCommGroup.toSeminormedAddGroup.toContinuousENorm
  have : (volume : Measure (ℝ × PDE.Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : IsOrderedModule ℝ (PDE.Mat d) :=
    IsOrderedModule.of_smul_nonneg fun a ha M hM =>
      Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hM).smul ha)
  have : ClosedIciTopology (PDE.Mat d) := ⟨fun M =>
    Matrix.posSemidef_is_closed.preimage (continuous_id.sub continuous_const)⟩
  have hloc := borel_coefficient_locallyIntegrable hlam hLam A hBorel hlo hhi
  have hbounds (z : ℝ × PDE.Vec d) := by
    have hgi := φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) hloc z
    have hl := integral_mono
      ((φ.integrable_normed (μ := volume)).smul_const (lam • 1)) hgi fun y =>
      smul_le_smul_of_nonneg_left (hlo (z - y).1 (z - y).2) (φ.nonneg_normed y)
    have hh := integral_mono hgi
      ((φ.integrable_normed (μ := volume)).smul_const (Lam • 1)) fun y =>
      smul_le_smul_of_nonneg_left (hhi (z - y).1 (z - y).2) (φ.nonneg_normed y)
    simpa [integral_smul_const, φ.integral_normed, one_smul, coefficientAt,
      borelSmoothCoefficient, convolution, lsmul_apply] using And.intro hl hh
  refine ⟨?_,?_,fun t v => (hbounds (t,v)).1,fun t v => (hbounds (t,v)).2⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      φ.contDiff_normed hloc
  · intro t v
    exact Matrix.isHermitian_iff_isSymm.mp
      (HypoellipticAleksandrov.posDef_of_loewner_lower hlam (hbounds (t,v)).1).isHermitian

/-- The shrinking bumps have a fixed ratio of outer and inner radii. -/
def borelCoefficientBump (d j : ℕ) : ContDiffBump (0 : ℝ × PDE.Vec d) :=
  ⟨(1 / ((j : ℝ) + 1)) / 2,1 / ((j : ℝ) + 1),by positivity,
    half_lt_self (by positivity)⟩

/-- Smooth, uniformly elliptic approximation exists with a.e. time--velocity convergence. -/
theorem borel_coefficient_approximation {d} lam Lam
    (hlam : 0 < lam) (hLam : lam ≤ Lam) A
    (hBorel : IsBorelCoefficient A) (hsymm : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A) :
    ∃ C : ℕ → CoefficientField d,
      (∀ j, IsSmoothCoefficient (C j) ∧ IsSymmetricCoefficient (C j) ∧
        HasLowerEllipticity lam (C j) ∧ HasUpperEllipticity Lam (C j)) ∧
      ∀ᵐ z ∂volume,
        Tendsto (fun j => coefficientAt (C j) z) atTop (𝓝 (coefficientAt A z)) := by
  have : (volume : Measure (ℝ × PDE.Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let B := borelEllipticRepresentative lam Lam A
  obtain ⟨hB,_,hBl,hBu,hBA⟩ :
    IsBorelCoefficient (borelEllipticRepresentative lam Lam A) ∧
    IsSymmetricCoefficient (borelEllipticRepresentative lam Lam A) ∧
    HasLowerEllipticity lam (borelEllipticRepresentative lam Lam A) ∧
    HasUpperEllipticity Lam (borelEllipticRepresentative lam Lam A) ∧
    coefficientAt (borelEllipticRepresentative lam Lam A) =ᵐ[volume] coefficientAt A := by
    classical
    let : SecondCountableTopology (PDE.Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    change Measurable (coefficientAt A) at hBorel
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact hBorel.ite
        ((measurableSet_le measurable_const hBorel).inter
          (measurableSet_le hBorel measurable_const)) measurable_const
    · intro t v
      unfold borelEllipticRepresentative
      split_ifs
      · exact hsymm t v
      · exact Matrix.isSymm_one.smul lam
    · intro t v
      unfold borelEllipticRepresentative
      split_ifs with h
      · exact h.1
      · exact le_rfl
    · intro t v
      unfold borelEllipticRepresentative
      split_ifs with h
      · exact h.2
      · gcongr
    · filter_upwards [hlo,hhi] with z hl hh
      exact ite_eq_left ⟨hl,hh⟩
  refine ⟨fun j => borelSmoothCoefficient (borelCoefficientBump d j) B,fun j => borelSmoothCoefficient_spec hlam hLam B hB hBl hBu _,?_⟩
  have hratio : ∀ᶠ j in atTop,
      (borelCoefficientBump d j).rOut ≤ 2 * (borelCoefficientBump d j).rIn := by
    filter_upwards with j
    dsimp [borelCoefficientBump]
    linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    tendsto_one_div_add_atTop_nhds_zero_nat hratio
    (borel_coefficient_locallyIntegrable hlam hLam B hB hBl hBu),hBA] with z hz heq
  rw [heq] at hz
  convert! hz using 1

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open scoped MatrixOrder Matrix.Norms.L2Operator

/-! # Sharp Euclidean column bounds for elliptic matrices -/

open scoped Matrix.Norms.Frobenius

/-! # The exact Frobenius contraction bound for the source coefficient error -/

section
variable {d : ℕ}

/-- Mathlib's Frobenius norm, named to make the Euclidean normalization explicit. -/
def borelFrobeniusNorm (M : PDE.Mat d) : ℝ := ‖M‖

/-- The Frobenius norm is the square root of the sum of squared entries. -/
theorem borelFrobeniusNorm_eq (M : PDE.Mat d) :
    borelFrobeniusNorm M = Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) := by
  simp [borelFrobeniusNorm, Matrix.frobenius_norm_def, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Real.sqrt_eq_rpow]

/-- The sharp ellipticity-to-Frobenius bound has the source factor sqrt d. -/
theorem borel_frobenius_norm_le {lam Lam} {A}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hlo : lam • 1 ≤ A) (hhi : A ≤ Lam • (1 : PDE.Mat d)) :
    borelFrobeniusNorm A ≤ Real.sqrt d * Lam := by
  have hs : (∑ i, ∑ j, A i j ^ 2) ≤ d * Lam ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin d, Lam ^ 2 := Finset.sum_le_sum fun j _ =>
        (by
          classical
          have hpos := (HypoellipticAleksandrov.posDef_of_loewner_lower hlam hlo).posSemidef
          have hgap := Matrix.le_iff.mp hhi
          have hcomm : Commute A (Lam • (1 : PDE.Mat d) - A) := by
            unfold Commute SemiconjBy
            simp [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
          have hd := (Matrix.nonneg_iff_posSemidef.mp (hcomm.mul_nonneg hpos.nonneg hgap.nonneg)).diag_nonneg (i := j)
          have hjj := hgap.diag_nonneg (i := j)
          have he : ∑ i, A j i * A i j = ∑ i, A i j ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [(Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian).apply, pow_two]
          have heprod : A * (Lam • (1 : PDE.Mat d) - A) = Lam • A - A * A := by
            rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
          rw [heprod] at hd
          simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,he] at hd
          simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_left,
            smul_eq_mul,mul_one,sub_nonneg] at hjj
          nlinarith only [hd,hjj,(hlam.le.trans hLam)])
      _ = _ := by simp
  rw [borelFrobeniusNorm_eq]
  have hnon : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by positivity
  have hsq := Real.sq_sqrt hnon
  apply (sq_le_sq₀ (Real.sqrt_nonneg (∑ i, ∑ j, A i j ^ 2)) (mul_nonneg (Real.sqrt_nonneg d) (hlam.le.trans hLam))).mp
  calc
    _ = _ := hsq
    _ ≤ _ := hs
    _ = _ := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Finite-dimensional Cauchy--Schwarz for the literal entrywise contraction. -/
theorem borel_matrix_contraction_le (M H : PDE.Mat d) :
    |matrixContraction M H| ≤ borelFrobeniusNorm M * borelFrobeniusNorm H := by
  have hplus := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ij : Fin d × Fin d => M ij.1 ij.2) (fun ij => H ij.1 ij.2)
  have hminus := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ij : Fin d × Fin d => -M ij.1 ij.2) (fun ij => H ij.1 ij.2)
  simp only [Fintype.sum_prod_type,neg_mul,Finset.sum_neg_distrib,neg_sq] at hplus hminus
  rw [borelFrobeniusNorm_eq,borelFrobeniusNorm_eq,abs_le]
  exact ⟨neg_le.mp hminus,hplus⟩

/-- The source error domination retains exactly 2 sqrt d times the upper bound. -/
theorem borel_coefficient_error_bound {lam Lam} {A C}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hAl : lam • 1 ≤ A) (hAu : A ≤ Lam • 1)
    (hCl : lam • 1 ≤ C) (hCu : C ≤ Lam • (1 : PDE.Mat d))
    H :
    |matrixContraction (C - A) H| ≤ 2 * Real.sqrt d * Lam * borelFrobeniusNorm H := by
  refine (borel_matrix_contraction_le (C - A) H).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg H))
  have ht := norm_sub_le C A
  change borelFrobeniusNorm (C - A) ≤ borelFrobeniusNorm C + borelFrobeniusNorm A at ht
  linarith only [borel_frobenius_norm_le hlam hLam hAl hAu,borel_frobenius_norm_le hlam hLam hCl hCu,ht]

end

open MeasureTheory

/-! # Lifting time--velocity null sets to phase space -/

/-- Tonelli lifts every a.e. time--velocity assertion, with no position dependence. -/
theorem borel_timeVelocity_ae_lift {d} {p : (ℝ × PDE.Vec d) → Prop}
    (hp : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ P ∂(volume : Measure (KineticPoint d)), p (P.time,P.velocity) := by
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × PDE.Vec d) × PDE.Vec d ≃ᵐ
        ℝ × (PDE.Vec d × PDE.Vec d)) volume volume := volume_preserving_prodAssoc
  exact (KineticPoint.measurePreserving_equivProd d).quasiMeasurePreserving.ae
    (((Measure.quasiMeasurePreserving_fst).comp ((MeasurePreserving.symm MeasurableEquiv.prodAssoc hassoc).comp ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)).quasiMeasurePreserving).ae hp)

open Filter Set
open scoped Matrix.Norms.Elementwise Topology

/-! # The fixed compact inner-cylinder coefficient error -/

/-- The coefficient defect is the absolute literal Hessian contraction. -/
def borelCoefficientError {d : ℕ} (C A : CoefficientField d)
    (H : KineticPoint d → PDE.Mat d) (P : KineticPoint d) : ℝ :=
  |matrixContraction (C P.time P.velocity - A P.time P.velocity) (H P)|

/-- On each fixed compact set the classical coefficient error vanishes in Lp. -/
theorem borel_inner_error {d} {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    A (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (C : ℕ → CoefficientField d)
    (hC : ∀ j, IsSmoothCoefficient (C j) ∧ IsSymmetricCoefficient (C j) ∧
      HasLowerEllipticity lam (C j) ∧ HasUpperEllipticity Lam (C j))
    (hc : ∀ᵐ z ∂volume,
      Tendsto (fun j => coefficientAt (C j) z) atTop (𝓝 (coefficientAt A z)))
    K (hK : IsCompact K)
    H (hH : ContinuousOn H K) {p} (hp : 0 < p) :
    (∀ j, ∀ᵐ P ∂(volume.restrict K), borelCoefficientError (C j) A H P ≤
      2 * Real.sqrt d * Lam * borelFrobeniusNorm (H P)) ∧
    (∀ j, MemLp (borelCoefficientError (C j) A H) (ENNReal.ofReal p)
      (volume.restrict K)) ∧
    Tendsto (fun j => (eLpNorm (borelCoefficientError (C j) A H)
      (ENNReal.ofReal p) (volume.restrict K)).toReal) atTop (𝓝 0) := by
  let : IsFiniteMeasureOnCompacts (volume : Measure (KineticPoint d)) :=
    Measure.IsFiniteMeasureOnCompacts.map
      volume
      (KineticPoint.homeomorphProd d).symm
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let : TopologicalSpace.PseudoMetrizableSpace (PDE.Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (PDE.Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (PDE.Mat d) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  change Measurable (coefficientAt A) at hBorel
  have hproj :=
    ((continuous_time (d := d)).prodMk (continuous_velocity)).measurable
  have hAm : AEStronglyMeasurable
      (fun P => A P.time P.velocity) (volume.restrict K) :=
    (hBorel.comp hproj).aestronglyMeasurable.restrict
  have hcontr : Continuous (fun z : PDE.Mat d × PDE.Mat d =>
      matrixContraction z.1 z.2) :=
    continuousOn_univ.mp (continuousOn_matrixContraction
      continuous_fst.continuousOn continuous_snd.continuousOn)
  have hm j : AEStronglyMeasurable (borelCoefficientError (C j) A H)
      (volume.restrict K) := by
    have hCs : Continuous (coefficientAt (C j)) := (hC j).1.continuous
    have he i k : Continuous (fun M : PDE.Mat d => M i k) :=
      (continuous_apply k).comp (continuous_apply i)
    refine continuous_abs.comp_aestronglyMeasurable ?_
    unfold matrixContraction
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (((he i k).comp_aestronglyMeasurable ((hCs.measurable.comp hproj).aestronglyMeasurable.restrict)).sub
          ((he i k).comp_aestronglyMeasurable hAm)).mul
          ((he i k).comp_aestronglyMeasurable (hH.aestronglyMeasurable hK.measurableSet))
  have hbounds j : ∀ᵐ P ∂(volume.restrict K), borelCoefficientError (C j) A H P ≤
      2 * Real.sqrt d * Lam * borelFrobeniusNorm (H P) := by
    filter_upwards [ae_restrict_of_ae (borel_timeVelocity_ae_lift hlo),
      ae_restrict_of_ae (borel_timeVelocity_ae_lift hhi)] with P hl hh
    exact borel_coefficient_error_bound hlam hLam hl hh
      ((hC j).2.2.1 P.time P.velocity) ((hC j).2.2.2 P.time P.velocity) (H P)
  have hFN : ContinuousOn (fun P => borelFrobeniusNorm (H P)) K := by
    have ht := Real.continuous_sqrt.comp_continuousOn (continuousOn_matrixContraction hH hH)
    convert ht using 1
    funext P
    simp [borelFrobeniusNorm_eq, matrixContraction, pow_two, Function.comp_def]
  obtain ⟨B,hB⟩ := hK.bddAbove_image hFN
  let M := max B 0
  have hHM P hP : borelFrobeniusNorm (H P) ≤ M :=
    (hB (mem_image_of_mem _ hP)).trans (le_max_left _ _)
  have hLam0 := hlam.le.trans hLam
  have hbound j : ∀ᵐ P ∂(volume.restrict K), borelCoefficientError (C j) A H P ≤
      2 * Real.sqrt d * Lam * M := by
    filter_upwards [hbounds j,ae_restrict_mem hK.measurableSet] with P hb hP
    exact hb.trans (mul_le_mul_of_nonneg_left (hHM P hP) (by positivity))
  refine ⟨hbounds,?_,borel_bounded_error_norm_tendsto (volume.restrict K) hp (by positivity)
    (fun j => borelCoefficientError (C j) A H) hm ?_ hbound (by
      filter_upwards [ae_restrict_of_ae (borel_timeVelocity_ae_lift hc)] with P hP
      have ht' := (hcontr.continuousAt.tendsto.comp
        ((hP.sub_const (A P.time P.velocity)).prodMk_nhds
          (tendsto_const_nhds (x := H P)))).abs
      simpa [coefficientAt, matrixContraction, borelCoefficientError] using ht')⟩
  · intro j
    apply (memLp_const (2 * Real.sqrt d * Lam * M)).of_le (hm j)
    filter_upwards [hbound j] with P hP
    simpa only [borelCoefficientError,Real.norm_eq_abs,abs_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt d * Lam * M)] using hP
  · exact fun j => Filter.Eventually.of_forall fun P => abs_nonneg _

/-! # Source norm stability under the vanishing classical coefficient error -/

section
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 1 ≤ p)
include hp

/-- The Lp triangle inequality with finite real-valued norms. -/
theorem borel_real_norm_add_le {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal +
      (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp))

/-- Vanishing nonnegative error implies convergence of the actual perturbed source norms. -/
theorem borel_source_norm_tendsto F (G e : ℕ → E → ℝ)
    (hF : MemLp F (ENNReal.ofReal p) μ)
    (he : ∀ j, MemLp (e j) (ENNReal.ofReal p) μ)
    (hGm : ∀ j, AEStronglyMeasurable (G j) μ)
    (hFn : ∀ᵐ z ∂μ, 0 ≤ F z) (hGn : ∀ j, ∀ᵐ z ∂μ, 0 ≤ G j z)
    (hen : ∀ j, ∀ᵐ z ∂μ, 0 ≤ e j z)
    (hclose : ∀ j, ∀ᵐ z ∂μ, |G j z - F z| ≤ e j z)
    (ht : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun j => (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal) atTop
      (𝓝 (eLpNorm F (ENNReal.ofReal p) μ).toReal) := by
  have hdom j : ∀ᵐ z ∂μ, ‖G j z‖ ≤ ‖(F + e j) z‖ := by
    filter_upwards [hFn,hGn j,hen j,hclose j] with z hFz hGz hez hcl
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hGz,Real.norm_of_nonneg (add_nonneg hFz hez)]
    exact by linarith only [(abs_le.mp hcl).2]
  have hGp j :=
    (hF.add (he j)).of_le (hGm j) (hdom j)
  have hu j := by
    apply (ENNReal.toReal_mono (hF.add (he j)).eLpNorm_ne_top
      (eLpNorm_mono_ae (hGm j) (hdom j))).trans
    exact borel_real_norm_add_le hp hF (he j)
  have hl j : (eLpNorm F (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal +
      (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal := by
    apply (ENNReal.toReal_mono ((hGp j).add (he j)).eLpNorm_ne_top
      (eLpNorm_mono_ae hF.aestronglyMeasurable ?_)).trans
    · exact borel_real_norm_add_le hp (hGp j) (he j)
    · filter_upwards [hFn,hGn j,hen j,hclose j] with z hFz hGz hez hcl
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg hFz,Real.norm_of_nonneg (add_nonneg hGz hez)]
      linarith only [(abs_le.mp hcl).1]
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := ht ε hε
  refine ⟨N,fun j hj => ?_⟩
  have hb := hN j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at hb
  rw [Real.dist_eq]
  have ha : |(eLpNorm (G j) (ENNReal.ofReal p) μ).toReal -
      (eLpNorm F (ENNReal.ofReal p) μ).toReal| ≤
      (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal := by
    rw [abs_le]
    constructor <;> linarith only [hu j,hl j]
  exact ha.trans_lt hb

end

/-! # Exhaustion of the source norm without a sign assumption on the estimate constant -/

/-- Eventual a.e. coverage exhausts the nonnegative finite source norm. -/
theorem borel_indicator_norm_tendsto {E} [MeasurableSpace E] {μ : Measure E}
    {p} (hp : 0 < p) (F : E → ℝ) (hF : MemLp F (ENNReal.ofReal p) μ)
    (hnn : ∀ᵐ z ∂μ, 0 ≤ F z) (S : ℕ → Set E) (hS : ∀ j, MeasurableSet (S j))
    (hcover : ∀ᵐ z ∂μ, ∀ᶠ j in atTop, z ∈ S j) :
    Tendsto (fun j => (eLpNorm ((S j).indicator F) (ENNReal.ofReal p) μ).toReal)
      atTop (𝓝 (eLpNorm F (ENNReal.ofReal p) μ).toReal) := by
  let G := fun j => (S j).indicator F
  have hG j := hF.indicator (hS j)
  have hGn j : ∀ᵐ z ∂μ, 0 ≤ G j z := by
    filter_upwards [hnn] with z hz
    by_cases hs : z ∈ S j
    · simpa [G, indicator_of_mem hs] using hz
    · simp [G, indicator_of_notMem hs, le_refl]
  have hmeas j :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hG j).aestronglyMeasurable.norm
  have hb j : ∀ᵐ z ∂μ, ‖‖G j z‖ ^ p‖ ≤ ‖F z‖ ^ p := by
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    by_cases hs : z ∈ S j
    · simp [G, indicator_of_mem hs, le_refl]
    · simp [G, indicator_of_notMem hs, norm_zero, norm_nonneg]
  have hc : ∀ᵐ z ∂μ, Tendsto (‖G · z‖ ^ p) atTop (𝓝 (‖F z‖ ^ p)) := by
    filter_upwards [hcover] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with j hj
    simp [G, indicator_of_mem hj]
  have hroot := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp
    (tendsto_integral_of_dominated_convergence (‖F ·‖ ^ p)
      hmeas (by
        simpa only [ENNReal.toReal_ofReal hp.le] using
          hF.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top) hb hc)
  have heq j : (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal =
      (∫ z, ‖G j z‖ ^ p ∂μ) ^ (1 / p) := by
    rw [abp_eLpNorm_toReal_nonneg hp (hG j) (hGn j)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hGn j] with z hz
    rw [Real.norm_of_nonneg hz]
  have heqF : (eLpNorm F (ENNReal.ofReal p) μ).toReal =
      (∫ z, ‖F z‖ ^ p ∂μ) ^ (1 / p) := by
    rw [abp_eLpNorm_toReal_nonneg hp hF hnn]
    congr 1
    apply integral_congr_ae
    filter_upwards [hnn] with z hz
    rw [Real.norm_of_nonneg hz]
  simpa only [Function.comp_def,← heq,← heqF,G] using hroot

open HypoellipticAleksandrov.Parabolic

/-! # The exact uniform smooth estimate and the two source norm choices -/

/-- The source permits either the full positive part or its positive-solution localisation. -/
abbrev borelSource {d : ℕ} (localised : Bool) (u f : KineticPoint d → ℝ) :
    KineticPoint d → ℝ :=
  if localised then {P | 0 < u P}.indicator (fun P => max (f P) 0)
  else fun P => max (f P) 0

/-- The source smooth estimate, with its constant fixed before coefficient and cylinder. -/
abbrev BorelSmoothEstimate {d : ℕ} (lam Lam p alpha C₀ : ℝ) (localised : Bool) : Prop :=
  ∀ A : CoefficientField d,
    IsSmoothCoefficient A → IsSymmetricCoefficient A →
    HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
    ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
    ∀ u f : KineticPoint d → ℝ,
    ContinuousOn u (closure (backwardCylinder P₀ R)) →
    IsKineticC112On u (backwardCylinder P₀ R) →
    Measurable f → MemLp (fun P => max (f P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
    (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
      backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
      C₀ * R ^ alpha * (eLpNorm (borelSource localised u f)
        (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal

/-- Both source variants are nonnegative pointwise. -/
theorem borelSource_nonneg {d} localised u f
    (P : KineticPoint d) : 0 ≤ borelSource localised u f P := by
  cases localised
  · exact le_max_right _ _
  · by_cases h : 0 < u P
    · simpa [borelSource, ite_true, indicator_of_mem (show P ∈ {z | 0 < u z} from h)] using
        le_max_right (f P) 0
    · simp [borelSource, ite_true, indicator_of_notMem (show P ∉ {z | 0 < u z} from h), le_refl]

/-- A nonnegative additive error changes either source variant by at most that error. -/
theorem borelSource_error_le {d} localised u f
    {e} (P : KineticPoint d) (he : 0 ≤ e P) :
    |borelSource localised u (f + e) P - borelSource localised u f P| ≤ e P := by
  have hscalar : |max (f P + e P) 0 - max (f P) 0| ≤ e P := by
    grind
  cases localised
  · exact hscalar
  · by_cases h : 0 < u P
    · simpa [borelSource, ite_true, indicator_of_mem (show P ∈ {z | 0 < u z} from h), Pi.add_apply] using
        hscalar
    · simp [borelSource, ite_true, indicator_of_notMem (show P ∉ {z | 0 < u z} from h), sub_self,
        abs_zero, he]

open scoped ENNReal

/-! # Source localisation and the perturbed backward operator -/

section
variable {d : ℕ}

/-- Backward cylinders are open in the existing physical coordinate topology. -/
theorem isOpen_backwardCylinder (P₀ : KineticPoint d) R (hR : 0 < R) :
    IsOpen (backwardCylinder P₀ R) := by
  have ho := isOpen_forwardCylinder (kineticReflection P₀) R hR
  rw [← kineticReflection_image_backwardCylinder] at ho
  exact (kineticReflectionHomeomorph d).isOpen_image.mp ho

/-- Local continuity of the solution suffices for its positive-set source localisation. -/
theorem borelSource_memLp {D} (hD : IsOpen D)
    localised (u f : KineticPoint d → ℝ) (hu : ContinuousOn u D)
    {p} (hf : MemLp (fun P => max (f P) 0) p (volume.restrict D)) :
    MemLp (borelSource localised u f) p (volume.restrict D) := by
  cases localised
  · exact hf
  · have heq : (D ∩ {P | 0 < u P}).indicator (fun P => max (f P) 0) =ᵐ[volume.restrict D]
        borelSource true u f := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with P hP
      simp [indicator, hP, borelSource]
    exact (hf.indicator (hu.isOpen_inter_preimage hD isOpen_Ioi).measurableSet).ae_eq heq

end

/-! # A concrete reflected inner-cylinder exhaustion -/

/-- A valid inner error scale for every natural index, starting at zero. -/
def borelInnerDelta (R : ℝ) (n : ℕ) : ℝ := R ^ 2 / (4 * ((n : ℝ) + 1))

section
variable (R : ℝ)

/-- Every scale is positive and below half the original time depth. -/
theorem borelInnerDelta_valid (hR : 0 < R) n :
    0 < borelInnerDelta R n ∧ borelInnerDelta R n < R ^ 2 / 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < 4 * ((n : ℝ) + 1) := by positivity
  have hR2 := sq_pos_of_pos hR
  refine ⟨div_pos hR2 hd,?_⟩
  rw [borelInnerDelta,div_lt_iff₀ hd]
  nlinarith only [hn,hR2]

/-- The scale tends to zero with the centre and original radius fixed. -/
theorem borelInnerDelta_tendsto :
    Tendsto (borelInnerDelta R) atTop (𝓝 0) := by
  have heq : borelInnerDelta R = fun (n : ℕ) => R ^ 2 / 4 * (1 / ((n : ℝ) + 1)) := by
    funext n
    simp only [borelInnerDelta]
    field_simp
  rw [heq]
  convert! tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R ^ 2 / 4) using 1
  simp

/-- Radius of the concrete reflected inner cylinder. -/
def borelInnerRadius (hR : 0 < R) (n : ℕ) : ℝ :=
  innerRatio R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2 * R

/-- Positivity holds at every index, without discarding the first cylinder. -/
theorem borelInnerRadius_pos hR n :
    0 < borelInnerRadius R hR n :=
  mul_pos (innerRatio_spec R hR _ (borelInnerDelta_valid R hR n).1
    (borelInnerDelta_valid R hR n).2).1 hR

/-- The inner radii tend to the original radius, including arbitrary real powers later. -/
theorem borelInnerRadius_tendsto hR :
    Tendsto (borelInnerRadius R hR) atTop (𝓝 R) := by
  have hs := (Real.continuous_sqrt.tendsto 1).comp (by simpa using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (((borelInnerDelta_tendsto R).const_mul 2).div_const (R ^ 2))))
  change Tendsto (fun n => Real.sqrt (1 - 2 * borelInnerDelta R n / R ^ 2) * R)
    atTop (𝓝 R)
  simpa using hs.mul_const R

end

/-- The source shifted backward centre for the concrete sequence. -/
def borelInnerCentre {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (n : ℕ) : KineticPoint d :=
  ⟨P₀.time - borelInnerDelta R n,
    P₀.position - borelInnerDelta R n • P₀.velocity,P₀.velocity⟩

/-- Every backward interior point eventually lies in the shifted inner cylinders. -/
theorem borel_inner_exhaustion {d} P₀ R hR
    (P : KineticPoint d) (hP : P ∈ backwardCylinder P₀ R) :
    ∀ᶠ n in atTop, P ∈ backwardCylinder (borelInnerCentre P₀ R n) (borelInnerRadius R hR n) := by
  obtain ⟨η,hη,hmem⟩ := innerCylinder_exhaustion (kineticReflection P₀) R hR
    (kineticReflection P) (by
      rw [← kineticReflection_image_backwardCylinder]
      exact mem_image_of_mem _ hP)
  filter_upwards [(tendsto_order.mp (borelInnerDelta_tendsto R)).2 η hη] with n hn
  have hm := hmem (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2 hn
  change P ∈ backwardCylinder
    ⟨P₀.time - borelInnerDelta R n,P₀.position - borelInnerDelta R n • P₀.velocity,
      P₀.velocity⟩ (borelInnerRadius R hR n)
  unfold borelInnerRadius
  rw [← kineticReflection_image_innerCylinder]
  exact ⟨kineticReflection P,hm,kineticReflection_involutive P⟩

/-! # The source's second limit from reflected inner cylinders to the original closure -/

/-- Inner estimates exhaust the original closure with the same constant and either source norm. -/
theorem borel_boundary_limit {d} p (hp : 1 ≤ p) (alpha C₀ : ℝ)
    localised (P₀ : KineticPoint d) R hR
    u f
    (hcont : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hLp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R)))
    (hinner : ∀ n, ∀ P ∈ closure (backwardCylinder
        (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary
        (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)) +
      C₀ * (borelInnerRadius R hR n) ^ alpha *
        (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder
            (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)))).toReal) :
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
  let Q := backwardCylinder P₀ R
  let Qn := fun n => backwardCylinder (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)
  let F := borelSource localised u f
  let M := sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R)
  let N := (eLpNorm F (ENNReal.ofReal p) (volume.restrict Q)).toReal
  have hQ := isOpen_backwardCylinder P₀ R hR
  have hQn n : IsOpen (Qn n) := isOpen_backwardCylinder _ _ (borelInnerRadius_pos R hR n)
  have hKn n : closure (Qn n) ⊆ Q := by
    have h := closure_reflected_innerCylinder_subset P₀ R hR (borelInnerDelta R n)
      (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
    rw [kineticReflection_image_innerCylinder] at h
    exact h
  have hQnQ n := subset_closure.trans (hKn n)
  have hFp : MemLp F (ENNReal.ofReal p) (volume.restrict Q) :=
    borelSource_memLp hQ localised u f (hcont.mono subset_closure) hLp
  have htF := borel_indicator_norm_tendsto (lt_of_lt_of_le zero_lt_one hp) F hFp
    (Filter.Eventually.of_forall (borelSource_nonneg localised u f)) Qn
    (fun n => (hQn n).measurableSet) (by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
      exact borel_inner_exhaustion P₀ R hR P hP)
  have heq n : eLpNorm ((Qn n).indicator F) (ENNReal.ofReal p) (volume.restrict Q) =
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (Qn n)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hQn n).measurableSet,
      Measure.restrict_restrict (hQn n).measurableSet,inter_eq_left.mpr (hQnQ n)]
  have htCoeff := ((tendsto_const_nhds (x := C₀)).mul
    ((Real.continuousAt_rpow_const R alpha (Or.inl hR.ne')).tendsto.comp
      (borelInnerRadius_tendsto R hR))).mul (by
    simpa only [heq] using htF)
  refine le_on_closure ?_ hcont continuousOn_const
  intro P hP
  apply le_of_forall_pos_le_add
  intro ε hε
  have hS : kineticBoundary P₀ R ⊆ closure (backwardCylinder P₀ R) := fun _ h => h.1
  obtain ⟨r,hr,hbound⟩ := boundary_value_le_of_close_map (by
    have h := (isCompact_closure_forwardCylinder (kineticReflection P₀) R hR).image
      (continuous_kineticReflection d)
    rw [kineticReflection_image_closure, kineticReflection_image_forwardCylinder,
      kineticReflection_involutive P₀] at h
    exact h) hcont hS hε
  obtain ⟨η,hη,hclose⟩ := reflectedInnerRetraction_uniformly_to_identity P₀ R hR r hr
  have hboundary : ∀ δ hδ0 hδlt, δ < η → ∀ P ∈ kineticBoundary ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩ (innerRatio R hR δ hδ0 hδlt * R), max (u P) 0 ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + ε := by
    intro δ hδ0 hδlt hδη P hP
    rw [← show reflectedInnerRetraction P₀ R hR δ hδ0 hδlt '' kineticBoundary P₀ R = kineticBoundary ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩ (innerRatio R hR δ hδ0 hδlt * R) from by
        change (kineticReflection ∘ (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt ∘
          kineticReflection)) '' _ = _
        simp [Function.comp_def]
        rw [← image_image,
          ← image_image (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt)
            kineticReflection, kineticReflection_image_kineticBoundary P₀ R hR,
          innerRetraction_image_exitBoundary,kineticReflection_image_innerExitBoundary]] at hP
    obtain ⟨x,hx,rfl⟩ := hP
    apply hbound (reflectedInnerRetraction P₀ R hR δ hδ0 hδlt) ?_ ?_ x hx
    · intro y hy
      apply subset_closure ((closure_reflected_innerCylinder_subset P₀ R hR δ hδ0 hδlt) ?_)
      rw [kineticReflection_image_innerCylinder]
      rw [← reflectedInnerRetraction_image_closure]
      exact mem_image_of_mem _ (hS hy)
    · exact fun y hy => hclose δ hδ0 hδlt hδη y (hS hy)
  have hb : ∀ᶠ n in atTop, u P ≤ M + ε + C₀ * borelInnerRadius R hR n ^ alpha *
      (eLpNorm F (ENNReal.ofReal p) (volume.restrict (Qn n))).toReal := by
    filter_upwards [(tendsto_order.mp (borelInnerDelta_tendsto R)).2 η hη,(borel_inner_exhaustion P₀ R hR P hP)] with n hn hPn
    have hs : sSup ((fun P => max (u P) 0) '' kineticBoundary
        (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)) ≤ M + ε := by
      apply csSup_le ((Holder.kineticBoundary_nonempty _
        (borelInnerRadius_pos R hR n)).image (fun P => max (u P) 0))
      rintro _ ⟨Z,hZ,rfl⟩
      exact hboundary (borelInnerDelta R n) (borelInnerDelta_valid R hR n).1
        (borelInnerDelta_valid R hR n).2 hn Z hZ
    linarith only [(hinner n P (subset_closure hPn)),hs]
  linarith only [(ge_of_tendsto ((tendsto_const_nhds (x := M + ε)).add htCoeff) hb)]

/-! # Passing the coefficient limit on a fixed compact inner cylinder -/

/-- The coefficient limit preserves the complete source estimate on a fixed inner cylinder. -/
theorem borel_smooth_inner_limit {d} lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    p (hp : 1 ≤ p) alpha C₀ localised
    (hsmooth : BorelSmoothEstimate (d := d) lam Lam p alpha C₀ localised)
    A (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (C : ℕ → CoefficientField d)
    (hC : ∀ j, IsSmoothCoefficient (C j) ∧ IsSymmetricCoefficient (C j) ∧
      HasLowerEllipticity lam (C j) ∧ HasUpperEllipticity Lam (C j))
    (hc : ∀ᵐ z ∂volume,
      Tendsto (fun j => coefficientAt (C j) z) atTop (𝓝 (coefficientAt A z)))
    {D} u f (hreg : IsKineticC112On u D)
    P₁ r (hr : 0 < r)
    (hK : IsCompact (closure (backwardCylinder P₁ r)))
    (hKD : closure (backwardCylinder P₁ r) ⊆ D) (hf : Measurable f)
    (hLp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₁ r)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₁ r)),
      backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₁ r), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) + C₀ * r ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₁ r))).toReal := by
  classical
  let Q := backwardCylinder P₁ r
  let K := closure Q
  let H := kineticVelocityHessian u
  have hH := hreg.continuousOn_kineticVelocityHessian.mono hKD
  let Hext := K.indicator H
  let e := fun j => borelCoefficientError (C j) A Hext
  have he0 j P : 0 ≤ e j P := abs_nonneg _
  have hQ := isOpen_backwardCylinder P₁ r hr
  have hQK : Q ⊆ K := subset_closure
  have hregQ := comparison_regular_mono hreg (hQK.trans hKD)
  let : SecondCountableTopology (PDE.Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (PDE.Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hproj : Measurable (fun P : KineticPoint d => (P.time,P.velocity)) :=
    (continuous_time.prodMk continuous_velocity).measurable
  have hem j : Measurable (e j) := by
    have hCs : Continuous (coefficientAt (C j)) := (hC j).1.continuous
    refine continuous_abs.measurable.comp ?_
    exact Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun k _ =>
        (((hCs.measurable.comp hproj).eval.eval).sub (hBorel.comp hproj).eval.eval).mul
          (hH.measurable_piecewise continuousOn_const hK.measurableSet).eval.eval
  have heq j : e j =ᵐ[volume.restrict K] borelCoefficientError (C j) A H := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
    simp [e, borelCoefficientError, Hext, indicator_of_mem hP]
  obtain ⟨_,hmraw,htraw⟩ := borel_inner_error hlam hLam A hBorel hlo hhi C hC hc K hK H hH
    (lt_of_lt_of_le zero_lt_one hp)
  have hmK j :=
    (hmraw j).ae_eq (heq j).symm
  have hμ := Measure.restrict_mono_set volume hQK
  have hme j := (hmK j).mono_measure hμ
  have hte : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
      (volume.restrict Q)).toReal) atTop (𝓝 0) := by
    have htK : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
        (volume.restrict K)).toReal) atTop (𝓝 0) := by
      simpa only [eLpNorm_congr_ae (heq _)] using htraw
    apply squeeze_zero (fun j => ENNReal.toReal_nonneg) _ htK
    intro j
    exact ENNReal.toReal_mono (hmK j).eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
  let G := fun j => borelSource localised u (f + e j)
  have hpert j := by
    apply (hLp.add (hme j)).of_le ((hf.add (hem j)).sup measurable_const).aestronglyMeasurable
    filter_upwards with P
    change ‖max (f P + e j P) 0‖ ≤ ‖max (f P) 0 + e j P‖
    simp only [Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (he0 j P))]
    bound
  have hGp j := borelSource_memLp hQ localised u (f + e j) hregQ.continuousOn (hpert j)
  have htG := borel_source_norm_tendsto hp (borelSource localised u f) G e
    (borelSource_memLp hQ localised u f hregQ.continuousOn hLp) hme
    (fun j => (hGp j).aestronglyMeasurable)
    (Filter.Eventually.of_forall (borelSource_nonneg localised u f))
    (fun j => Filter.Eventually.of_forall (borelSource_nonneg localised u (f + e j)))
    (fun j => Filter.Eventually.of_forall (he0 j))
    (fun j => Filter.Eventually.of_forall fun P => borelSource_error_le localised u f P (he0 j P))
    hte
  have hineq j : ∀ P ∈ K, u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) +
      C₀ * r ^ alpha * (eLpNorm (G j) (ENNReal.ofReal p) (volume.restrict Q)).toReal := by
    apply hsmooth (C j) (hC j).1 (hC j).2.1 (hC j).2.2.1 (hC j).2.2.2
      P₁ r hr u (f + e j) (hreg.continuousOn.mono hKD) hregQ (hf.add (hem j)) (hpert j)
    filter_upwards [hsub,ae_restrict_mem hQ.measurableSet] with P hsubP hP
    have heP : e j P = borelCoefficientError (C j) A H P := by
      simp [e, borelCoefficientError, Hext, indicator_of_mem (hQK hP)]
    dsimp only [borelCoefficientError,H] at heP
    change _ ≤ f P + e j P
    rw [heP]
    linarith only [show backwardOperatorOfTimeVelocityCoefficient (C j) u P - backwardOperatorOfTimeVelocityCoefficient A u P = -matrixContraction ((C j) P.time P.velocity - A P.time P.velocity) (kineticVelocityHessian u P) from by
        rw [backwardOperatorOfTimeVelocityCoefficient_apply,
          backwardOperatorOfTimeVelocityCoefficient_apply]
        unfold matrixContraction
        simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
        ring,hsubP,neg_le_abs (matrixContraction
      (C j P.time P.velocity - A P.time P.velocity) (H P))]
  intro P hP
  exact ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul htG))
    (Filter.Eventually.of_forall fun j => hineq j P hP)

/-! # The source smooth-to-Borel passage for time--velocity coefficient class (a) -/

/-- Source lemma Lemma 6.4, class (a), with C₀ fixed before all coefficient and solution data. -/
theorem kinetic_abp_smooth_to_borel {d}
    lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    p (hp : 1 ≤ p) (alpha C₀ : ℝ) localised
    (hsmoothEstimate :
      ∀ A : CoefficientField d,
        IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
        ∀ P₀ R, 0 < R →
        ∀ u f,
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        IsKineticC112On u (backwardCylinder P₀ R) →
        Measurable f → MemLp (fun P => max (f P) 0)
          (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
        ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
          sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C₀ * R ^ alpha * (eLpNorm (borelSource localised u f)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal)
    A (hBorel : IsBorelCoefficient A)
    (hsymm : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (P₀ : KineticPoint d) R (hR : 0 < R)
    u f
    (hcont : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hreg : IsKineticC112On u (backwardCylinder P₀ R))
    (hf : Measurable f) (hLp : MemLp (fun P => max (f P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
      backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C,hC,hc⟩ := borel_coefficient_approximation lam Lam hlam hLam A hBorel hsymm hlo hhi
  apply borel_boundary_limit p hp alpha C₀ localised P₀ R hR u f hcont hLp
  intro n P hP
  have hk := isCompact_closure_reflected_innerCylinder P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  have hKD := closure_reflected_innerCylinder_subset P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  rw [kineticReflection_image_innerCylinder] at hk hKD
  have hμ := Measure.restrict_mono_set volume (subset_closure.trans hKD)
  exact borel_smooth_inner_limit lam Lam hlam hLam p hp alpha C₀ localised hsmoothEstimate
    A hBorel hlo hhi C hC hc u f hreg (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)
    (borelInnerRadius_pos R hR n) hk hKD hf (hLp.mono_measure hμ)
    (hsub.filter_mono (ae_mono hμ)) P hP

end HypoellipticAleksandrov.KineticAleksandrov
