/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteGaussianTilt
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Topology

/-! Coordinatewise Stein integration by parts for a finite product of standard Gaussians. -/

/-- Lift one-dimensional Gaussian Stein integration by parts to one coordinate of a finite
product of independent standard normal variables. The hypotheses give the sectionwise density
integrability needed by the one-dimensional lemma and the product integrability needed for
Fubini. -/
theorem gaussianReal_pi_coordinate_stein
    {n : ℕ} (i : Fin (n + 1))
    (g D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hg : ∀ y r, HasDerivAt
      (fun s => g ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
        (s, y)) i)
      (D ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (r, y)) i) r)
    (hgp : ∀ y, Integrable (fun r => g
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (r, y)) i *
        (-r * gaussianPDFReal 0 1 r)) volume)
    (hDp : ∀ y, Integrable (fun r => D
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (r, y)) i *
        gaussianPDFReal 0 1 r) volume)
    (hprod : ∀ y, Integrable (fun r => g
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (r, y)) i *
        gaussianPDFReal 0 1 r) volume)
    (hleft : Integrable (fun p => p.1 * g
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm p) i)
      ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)))
    (hright : Integrable (fun p => D
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm p) i)
      ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1))) :
    ∫ x, x i * g x i ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) =
      ∫ x, D x i ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let μ := gaussianReal 0 1
  let ν := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have hsections : ∀ y, (∫ r, r * g (e.symm (r, y)) i ∂μ) =
      ∫ r, D (e.symm (r, y)) i ∂μ := by
    intro y
    simpa [μ] using gaussianReal_standard_stein
      (fun r => g (e.symm (r, y)) i)
      (fun r => D (e.symm (r, y)) i)
      (fun r => hg y r)
      (by fun_prop)
      (by fun_prop)
      (by fun_prop)
  trans ∫ p, D (e.symm p) i ∂μ.prod ν
  · trans ∫ p, p.1 * g (e.symm p) i ∂μ.prod ν
    · calc
        ∫ x, x i * g x i ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
            ∫ x, (e x).1 * g (e.symm (e x)) i ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
              apply integral_congr_ae
              filter_upwards [] with x
              rw [e.symm_apply_apply]
              rfl
        _ = ∫ p, p.1 * g (e.symm p) i ∂μ.prod ν :=
              mp.integral_comp' (fun p => p.1 * g (e.symm p) i)
    rw [integral_prod_symm _ hleft, ← (integral_prod_symm _ hright).symm]
    apply integral_congr_ae
    exact ae_of_all _ hsections
  calc
    ∫ p, D (e.symm p) i ∂μ.prod ν =
        ∫ x, D (e.symm (e x)) i ∂Measure.pi fun _ => μ :=
          (mp.integral_comp' (fun p => D (e.symm p) i)).symm
    _ = ∫ x, D x i ∂Measure.pi fun _ => μ := by
          simp

/-- The coordinatewise product Stein identities give Gaussian integration by parts after any
linear image of the standard Gaussian vector. The covariance entries are the row inner products
of the matrix `A`, so the statement remains valid when the image covariance is singular. -/
theorem gaussianLinearImage_pi_integration_by_parts
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : (Fin (n + 1) → ℝ) → ℝ)
    (D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hGint : ∀ k, Integrable
      (fun x => x k * G (fun r => ∑ l, A r l * x l))
      (Measure.pi fun _ => gaussianReal 0 1))
    (hcoord : ∀ k,
      ∫ x, x k * G (fun r => ∑ l, A r l * x l)
          ∂(Measure.pi fun _ => gaussianReal 0 1) =
        ∫ x, (∑ j, A j k * D (fun r => ∑ l, A r l * x l) j)
          ∂Measure.pi fun _ => gaussianReal 0 1)
    (hDint : ∀ j, Integrable
      (fun x => D (fun r => ∑ l, A r l * x l) j)
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1))
    (i : Fin (n + 1)) :
    ∫ x, (∑ k, A i k * x k) * G (fun r => ∑ l, A r l * x l)
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∑ j, (∑ k, A i k * A j k) *
        ∫ x, D (fun r => ∑ l, A r l * x l) j
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let μ := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
  let X : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun x i => ∑ k, A i k * x k
  have hsumD (k : Fin (n + 1)) :
      ∫ x, (∑ j, A j k * D (X x) j) ∂μ =
        ∑ j, A j k * ∫ x, D (X x) j ∂μ := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
    · intro j hj
      exact (hDint j).const_mul _
  calc
    ∫ x, (∑ k, A i k * x k) * G (fun r => ∑ l, A r l * x l) ∂μ =
        ∫ x, ∑ k, A i k * (x k * G (X x)) ∂μ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x => by rw [show (fun x =>
                                           (∑ k, A i k * x k) * G (X x)) =
                                           fun x => ∑ k, A i k * (x k * G (X x)) by
                                           funext x
                                           rw [Finset.sum_mul]
                                           apply Finset.sum_congr rfl
                                           intro k hk
                                           ring])
    _ = ∑ k, A i k * ∫ x, x k * G (X x) ∂μ := by
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro k hk
            rw [integral_const_mul]
          · intro k hk
            fun_prop
    _ = ∑ k, A i k * ∫ x, (∑ j, A j k * D (X x) j) ∂μ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hcoord k]
    _ = ∑ k, A i k * ∑ j, A j k * ∫ x, D (X x) j ∂μ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hsumD k]
  calc
    _ = ∑ k, ∑ j, A i k * (A j k * ∫ x, D (X x) j ∂μ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
    _ = ∑ j, ∑ k, (A i k * A j k) *
          ∫ x, D (X x) j ∂μ := by
          rw [Finset.sum_comm]
          grind
    _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]

/-- The finite centered joint-Gaussian representation writes every Gaussian family as a linear image
of independent standard normals. The covariance is the row Gram matrix of the image matrix,
including when that matrix is singular. -/
theorem centeredJointlyGaussian_standardLinearRepresentation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Z : Ω → Fin (n + 1) → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      P.map Z = (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map
        (fun x => Matrix.mulVec A x) ∧
      ∀ i j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) =
        ∑ k, A i k * A j k := by
  classical
  obtain ⟨S, hS, hLaw, hEntry⟩ := represent P Z hZ
  let A := CFC.sqrt S
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let L := toEuclideanCLM (𝕜 := ℝ) A
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hrootmap : ((stdGaussian E).map L).map WithLp.ofLp =
      (Measure.pi fun _ => gaussianReal 0 1).map
        (Matrix.mulVec A) := by
    rw [Measure.map_map (WithLp.measurable_ofLp 2 (Fin (n + 1) → ℝ))
      L.continuous.measurable, show stdGaussian E =
        (Measure.pi fun _ => gaussianReal 0 1).map
          (WithLp.toLp 2) by
      rw [stdGaussian_eq_map_pi_orthonormalBasis b]
      congr 1
      funext x
      ext i
      simpa [b, EuclideanSpace.basisFun_repr] using (congrArg (· i) (b.sum_repr (WithLp.toLp 2 x)).symm).symm, Measure.map_map (((WithLp.measurable_ofLp 2 (Fin (n + 1) → ℝ)).comp
      L.continuous.measurable)) (by fun_prop)]
    congr 1
  let Y : Ω → E := fun ω => WithLp.toLp 2 (Z ω)
  have hmapY := hLaw
  have hZae : AEMeasurable Z P := by
    apply AEMeasurable.of_eval
    intro i
    exact hZ.2.1 i
  have hYae : AEMeasurable Y P := by
    fun_prop
  have hAself : IsSelfAdjoint A := by
    exact (CFC.sqrt_nonneg S).isSelfAdjoint
  have hAsymm (i j : Fin (n + 1)) : A i j = A j i := by
    simpa using (congrArg (· i j) hAself).symm
  refine ⟨A, ?_, ?_⟩
  · trans (P.map Y).map (WithLp.ofLp)
    · calc
        P.map Z = P.map (WithLp.ofLp ∘ Y) := by
          congr 1
        _ = (P.map Y).map (WithLp.ofLp) :=
          (AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_ofLp 2 _).aemeasurable hYae).symm
    rw [hmapY]
    refine Eq.trans ?_ hrootmap
    simp [multivariateGaussian, zero_add]
    rfl
  intro i j
  rw [← hEntry i j, ← show A * A = S by
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hAsymm k j]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal NNReal

/-! Automatic Gaussian Stein integrability for bounded tests and bounded derivatives. -/

private lemma integrable_abs_mul_gaussianPDFReal_standard :
    Integrable (fun r => |r| * gaussianPDFReal 0 1 r) volume := by
  have hid : Integrable id (gaussianReal 0 1) := IsGaussian.integrable_id
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num)] at hid
  simpa [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), mul_comm] using ((integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1)
      (by filter_upwards [] with r; exact gaussianPDF_lt_top)).mp hid).norm

/-- A bounded smooth scalar test and a bounded coordinate derivative automatically satisfy all
sectionwise density and global product-integrability assumptions of the finite-product Stein
lemma. -/
theorem gaussianReal_pi_coordinate_stein_of_bounded
    {n : ℕ} (i : Fin (n + 1))
    (g : (Fin (n + 1) → ℝ) → ℝ)
    (D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hg : ∀ y r, HasDerivAt
      (fun s => g ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
        (s, y)))
      (D ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (r, y)) i) r)
    (hgMeas : Measurable g) (hDMeas : Measurable D)
    (B₁ B₂ : ℝ)
    (hgBound : ∀ x, ‖g x‖ ≤ B₁)
    (hDBound : ∀ x, ‖D x i‖ ≤ B₂) :
    ∫ x, x i * g x ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) =
      ∫ x, D x i ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let μ := gaussianReal 0 1
  let ν := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let μprod := μ.prod ν
  let : IsProbabilityMeasure ν := inferInstance
  let : IsProbabilityMeasure μprod := inferInstance
  have hfst : MeasurePreserving Prod.fst μprod μ := measurePreserving_fst
  have hfirst : Integrable Prod.fst μprod := by
    have hmap : Integrable id (μprod.map Prod.fst) := by
      exact hfst.map_eq ▸ IsGaussian.integrable_id
    exact hmap.comp_measurable measurable_fst
  have hleft : Integrable (fun p =>
      p.1 * g (e.symm p)) μprod := by
    have hdom :=
      hfirst.norm.const_mul B₁
    apply hdom.mono'
    · fun_prop
    · filter_upwards [] with p
      rw [norm_mul _ _]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hgBound _) (norm_nonneg _)) ?_
      ring
  have hright : Integrable (fun p => D (e.symm p) i) μprod := by
    exact Integrable.of_bound (Measurable.eval (hDMeas.comp e.symm.measurable)).aestronglyMeasurable B₂
      (ae_of_all _ fun p => hDBound _)
  have hDp : ∀ y : Fin n → ℝ, Integrable (fun r =>
      D (e.symm (r, y)) i * gaussianPDFReal 0 1 r) volume := by
    intro y
    have hdom :=
      (integrable_gaussianPDFReal 0 1).const_mul B₂
    apply hdom.mono'
    · fun_prop
    · filter_upwards [] with r
      have hpdf := gaussianPDFReal_nonneg 0 1 r
      simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hpdf]
      exact mul_le_mul_of_nonneg_right (hDBound _) hpdf
  have hprod : ∀ y : Fin n → ℝ, Integrable (fun r =>
      g (e.symm (r, y)) * gaussianPDFReal 0 1 r) volume := by
    intro y
    apply ((integrable_gaussianPDFReal 0 1).const_mul B₁).mono'
    · fun_prop
    · filter_upwards [] with r
      have hpdf := gaussianPDFReal_nonneg 0 1 r
      simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hpdf]
      exact mul_le_mul_of_nonneg_right (hgBound _) hpdf
  simpa [e, μ, ν, μprod] using
    gaussianReal_pi_coordinate_stein i (fun x _ => g x) D hg (by
      intro y
      have hdom :=
        integrable_abs_mul_gaussianPDFReal_standard.const_mul B₁
      apply hdom.mono'
      · fun_prop
      · filter_upwards [] with r
        have hpdf := gaussianPDFReal_nonneg 0 1 r
        simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hpdf]
        exact mul_le_mul_of_nonneg_right (hgBound _) (mul_nonneg (abs_nonneg _) hpdf)) hDp hprod hleft hright

/-- The bounded product Stein theorem gives covariance integration by parts for every linear image
of a standard Gaussian vector, including singular images. The derivative and the test itself only
need uniform pointwise bounds. -/
theorem gaussianLinearImage_pi_integration_by_parts_of_bounded
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : (Fin (n + 1) → ℝ) → ℝ)
    (D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hderiv : ∀ k (y : Fin n → ℝ) r,
      HasDerivAt
        (fun s => G (fun i => ∑ l, A i l *
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm (s, y) l))
        (∑ j, A j k * D
          (fun i => ∑ l, A i l *
            (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm (r, y) l) j) r)
    (hGMeas : Measurable G) (hDMeas : Measurable D)
    (BG BD : ℝ)
    (hGBound : ∀ (x : Fin (n + 1) → ℝ),
      ‖G (fun i => ∑ l, A i l * x l)‖ ≤ BG)
    (hDBound : ∀ (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
      ‖D (fun i => ∑ l, A i l * x l) j‖ ≤ BD)
    (i : Fin (n + 1)) :
    ∫ x, (∑ k, A i k * x k) * G (fun r => ∑ l, A r l * x l)
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∑ j, (∑ k, A i k * A j k) *
        ∫ x, D (fun r => ∑ l, A r l * x l) j
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  classical
  let μ :=
    Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1
  let T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x i => ∑ l, A i l * x l
  let Gstd : (Fin (n + 1) → ℝ) → ℝ := fun x => G (T x)
  let Dstd : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x k =>
    ∑ j, A j k * D (T x) j
  have hDstdMeas : Measurable Dstd := by
    fun_prop
  have hDstdBound (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
      ‖Dstd x k‖ ≤ ∑ j, |A j k| * BD := by
    refine le_of_eq_of_le rfl ?_
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul, Real.norm_eq_abs]
    bound
  have hcoord : ∀ k : Fin (n + 1),
      ∫ x, x k * Gstd x ∂μ = ∫ x, Dstd x k ∂μ := by
    intro k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    have hDbound' := hDstdBound k
    exact gaussianReal_pi_coordinate_stein_of_bounded k Gstd Dstd (by
      intro y r
      simpa [e, Gstd, Dstd, T] using hderiv k y r)
      (by fun_prop) hDstdMeas BG _ hGBound hDbound'
  have hGint : ∀ k : Fin (n + 1), Integrable (fun x => x k * Gstd x) μ := by
    intro k
    have hxk : Integrable (· k) μ :=
      MeasureTheory.integrable_eval IsGaussian.integrable_id
    apply (hxk.norm.const_mul BG).mono'
    · fun_prop
    · filter_upwards [] with x
      rw [norm_mul _ _]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (hGBound x) (norm_nonneg _)) ?_
      ring
  have hGint' : ∀ k : Fin (n + 1),
      Integrable (fun x => x k * G (T x)) μ := by
    assumption
  have hDint' : ∀ j : Fin (n + 1),
      Integrable (fun x => D (T x) j) μ := by
    have hDbd : ∀ j x, ‖D (T x) j‖ ≤ BD := by
      intro j x
      simpa [T] using hDBound x j
    intro j
    exact Integrable.of_bound (hDMeas.comp (by fun_prop)).eval.aestronglyMeasurable
      BD (ae_of_all _ (hDbd j))
  simpa [μ, T] using
    gaussianLinearImage_pi_integration_by_parts A G D hGint' hcoord hDint' i

/-! Exponential Markov bounds for centered one-dimensional Gaussian tails. -/

/-- Chernoff's upper-tail bound for a centered Gaussian with positive variance. -/
theorem gaussianReal_upper_tail_bound (v : ℝ≥0) (b : ℝ)
    (hv : 0 < v) (hb : 0 ≤ b) :
    gaussianReal 0 v (Set.Ioi b) ≤
      ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * v))) := by
  let s := b / v
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (s * x))
  let ε := ENNReal.ofReal (Real.exp (s * b))
  trans gaussianReal 0 v {x | ε ≤ f x}
  · exact measure_mono (by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left hx.le
      positivity)
  refine le_of_le_of_eq (meas_ge_le_lintegral_div (Measurable.aemeasurable ?_) (by positivity) (by simp [ε])) ?_
  · fun_prop
  conv_lhs => lhs; equals ENNReal.ofReal (Real.exp (v * s ^ 2 / 2)) =>
    rw [(ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s) (ae_of_all _ (fun x => (Real.exp_pos _).le))).symm]
    congr 1
    change mgf id (gaussianReal 0 v) s = _
    simp [mgf_id_gaussianReal]
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2
  dsimp [s]
  field_simp
  ring

/-- Chernoff's lower-tail bound for a centered Gaussian; obtained by symmetry from the upper-tail
bound. -/
theorem gaussianReal_lower_tail_bound (v : ℝ≥0) (b : ℝ)
    (hv : 0 < v) (hb : b ≤ 0) :
    gaussianReal 0 v (Set.Iio b) ≤
      ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * v))) := by
  calc
    gaussianReal 0 v (Set.Iio b) =
        gaussianReal 0 v ((fun x => -x) ⁻¹' Set.Ioi (-b)) := by simp
    _ = (gaussianReal 0 v).map (fun x => -x) (Set.Ioi (-b)) := by
          rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    _ = gaussianReal 0 v (Set.Ioi (-b)) := by
          simp [gaussianReal_map_neg]
    _ ≤ ENNReal.ofReal (Real.exp (-(-b) ^ 2 / (2 * v))) :=
          gaussianReal_upper_tail_bound v _ hv (neg_nonneg.mpr hb)
  apply le_of_eq
  ring

/-- A finite Wick tilt shifts a Gaussian barrier coordinate by the covariance pairing; the
barrier-violation expectation is bounded by the Gaussian Chernoff tail of that shifted coordinate.
This form includes the two-root tilt used in the mixed-cutoff GMC kernel. -/
theorem finite_gaussian_tilt_barrier_tail_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (tilt : ι → ℝ) (j : ι) (b : ℝ)
    (hgap : ∑ k, gaussianCovariance P (fun ω => Z ω j)
      (fun ω => Z ω k) * tilt k < b)
    (hv : 0 < gaussianVariance P (fun ω => Z ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ k, tilt k * Z ω k) -
          (∑ k, ∑ l, tilt k * gaussianCovariance P
            (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
      (Set.indicator {ω | b < Z ω j} (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
        ENNReal.ofReal (Real.exp
          (-(b - ∑ k, gaussianCovariance P (fun ω => Z ω j)
              (fun ω => Z ω k) * tilt k) ^ 2 /
            (2 * gaussianVariance P (fun ω => Z ω j)))) := by
  classical
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P Z hZ j
  let Zi := (Z · j)
  let shift : ι → ℝ := fun k => ∑ l, gaussianCovariance P
    (fun ω => Z ω k) (fun ω => Z ω l) * tilt l
  let m := ∑ k, gaussianCovariance P
    (fun ω => Z ω j) (fun ω => Z ω k) * tilt k
  let event : (ι → ℝ) → ℝ≥0∞ := fun z => if b < z j then 1 else 0
  have hZi := hZ.2.1 j
  have hvNN : 0 < v := by exact_mod_cast hvar.symm ▸ hv
  have hgap' := sub_pos.mpr hgap
  have hTilt := finite_gaussian_tilt P Z hZ tilt event (by
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) ?_ ?_
    · exact measurable_const
    · exact measurable_const)
  have hshiftEvent (ω : Ω) :
      event (fun k => Z ω k + shift k) =
        Set.indicator {ω' | b - m < Zi ω'} (fun _ => 1) ω := by
    change (if b < Z ω j + m then 1 else 0) =
      (if b - m < Zi ω then 1 else 0)
    by_cases h : b < Z ω j + m
    · have h' : b - m < Zi ω := by dsimp [Zi]; linarith
      simp [h, h']
    · have h' : ¬ b - m < Zi ω := by linarith
      simp [h, h']
  have hTail :
      ∫⁻ ω, event (fun k => Z ω k + shift k) ∂P ≤
        ENNReal.ofReal (Real.exp (-(b - m) ^ 2 /
          (2 * gaussianVariance P (fun ω => Z ω j)))) := by
    conv_lhs => equals gaussianReal 0 v (Set.Ioi (b - m)) =>
      calc
        _ = ∫⁻ ω, (Set.indicator {ω | b - m < Zi ω}
            (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
              apply lintegral_congr_ae
              exact ae_of_all _ hshiftEvent
        _ = P.map Zi (Set.Ioi (b - m)) := by
              rw [show {ω | b - m < Zi ω} = Zi ⁻¹' Set.Ioi (b - m) by
                ext ω
                rfl]
              exact Eq.trans (lintegral_indicator_one₀
                (hZi.nullMeasurableSet_preimage measurableSet_Ioi)) (Measure.map_apply_of_aemeasurable hZi measurableSet_Ioi).symm
        _ = gaussianReal 0 v (Set.Ioi (b - m)) := by rw [hmap]
    simpa only [← hvar] using gaussianReal_upper_tail_bound v _ hvNN hgap'.le
  refine le_of_eq_of_le ?_ hTail
  assumption

/-- A finite Wick tilt also admits a Gaussian lower-tail estimate after the coordinate's shifted
mean has crossed the barrier. This is the coarse-coordinate estimate under the two-root tilt in
the good-mass construction. -/
theorem finite_gaussian_tilt_barrier_lower_tail_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (tilt : ι → ℝ) (j : ι) (b : ℝ)
    (hgap : b < ∑ k, gaussianCovariance P (fun ω => Z ω j)
      (fun ω => Z ω k) * tilt k)
    (hv : 0 < gaussianVariance P (fun ω => Z ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ k, tilt k * Z ω k) -
          (∑ k, ∑ l, tilt k * gaussianCovariance P
            (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
      (Set.indicator {ω | Z ω j < b} (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
        ENNReal.ofReal (Real.exp
          (-((∑ k, gaussianCovariance P (fun ω => Z ω j)
              (fun ω => Z ω k) * tilt k) - b) ^ 2 /
            (2 * gaussianVariance P (fun ω => Z ω j)))) := by
  classical
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P Z hZ j
  let Zi := (Z · j)
  let shift : ι → ℝ := fun k => ∑ l, gaussianCovariance P
    (fun ω => Z ω k) (fun ω => Z ω l) * tilt l
  let m := ∑ k, gaussianCovariance P
    (fun ω => Z ω j) (fun ω => Z ω k) * tilt k
  let event : (ι → ℝ) → ℝ≥0∞ := fun z => if z j < b then 1 else 0
  have hZi := hZ.2.1 j
  have hvNN : 0 < v := by exact_mod_cast hvar.symm ▸ hv
  have hTilt := finite_gaussian_tilt P Z hZ tilt event (by
    refine Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const) ?_ ?_
    · exact measurable_const
    · exact measurable_const)
  have hshiftEvent (ω : Ω) :
      event (fun k => Z ω k + shift k) =
        Set.indicator {ω' | Zi ω' < b - m} (fun _ => 1) ω := by
    change (if Z ω j + m < b then 1 else 0) =
      (if Zi ω < b - m then 1 else 0)
    by_cases h : Z ω j + m < b
    · have h' : Zi ω < b - m := by dsimp [Zi]; linarith
      simp [h, h']
    · have h' : ¬ Zi ω < b - m := by linarith
      simp [h, h']
  have hTail :
      ∫⁻ ω, event (fun k => Z ω k + shift k) ∂P ≤
        ENNReal.ofReal (Real.exp (-(m - b) ^ 2 /
          (2 * gaussianVariance P (fun ω => Z ω j)))) := by
    have hgauss := gaussianReal_lower_tail_bound v _ hvNN (sub_neg.mpr hgap).le
    conv_lhs => equals gaussianReal 0 v (Set.Iio (b - m)) =>
      calc
        _ = ∫⁻ ω, (Set.indicator {ω | Zi ω < b - m}
            (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
              apply lintegral_congr_ae
              exact ae_of_all _ hshiftEvent
        _ = P.map Zi (Set.Iio (b - m)) := by
              rw [show {ω | b - m > Zi ω} = Zi ⁻¹' Set.Iio (b - m) by
                ext ω
                simp [Zi]]
              exact Eq.trans (lintegral_indicator_one₀
                (hZi.nullMeasurableSet_preimage measurableSet_Iio)) (Measure.map_apply_of_aemeasurable hZi measurableSet_Iio).symm
        _ = gaussianReal 0 v (Set.Iio (b - m)) := by rw [hmap]
    rw [← hvar, show -(b - m) ^ 2 = -(m - b) ^ 2 by ring] at hgauss
    exact hgauss
  refine le_of_eq_of_le ?_ hTail
  assumption

/-- The finite Gaussian tilt corresponding to two equal-charge roots. -/
def twoRootTilt {ι : Type*} [DecidableEq ι]
    (root₁ root₂ : ι) (g : ℝ) : ι → ℝ :=
  fun i => if i = root₁ then g else if i = root₂ then g else 0

/-- The Wick product of two root exponentials is the common two-root Gaussian tilt density,
multiplied by the deterministic exponential of the cross covariance. -/
theorem finite_gaussian_two_root_wick_tilt_integral_identity
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (root₁ root₂ : ι) (h₁₂ : root₁ ≠ root₂) (g : ℝ)
    (B : Ω → ℝ≥0∞) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₁))) *
      ENNReal.ofReal (Real.exp
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₂))) * B ω ∂P =
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
        (fun ω => Z ω root₁) (fun ω => Z ω root₂))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
            (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
              gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
              twoRootTilt root₁ root₂ g j) / 2)) * B ω ∂P := by
  classical
  let tilt := twoRootTilt root₁ root₂ g
  have hcoef (i : ι) : tilt i =
      (if i = root₁ then g else 0) + (if i = root₂ then g else 0) := by
    by_cases hi₁ : i = root₁
    · subst i
      simp [tilt, twoRootTilt, h₁₂]
    · by_cases hi₂ : i = root₂
      · subst i
        simp [tilt, twoRootTilt, hi₁]
      · simp [tilt, twoRootTilt, hi₁, hi₂]
  have hlin (ω : Ω) : ∑ i, tilt i * Z ω i =
      g * Z ω root₁ + g * Z ω root₂ := by
    trans ∑ i, ((if i = root₁ then g else 0) * Z ω i +
      (if i = root₂ then g else 0) * Z ω i)
    · grind
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hquad : (∑ i, ∑ j, tilt i *
      gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) =
      g ^ 2 * gaussianVariance P (fun ω => Z ω root₁) +
        g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
          (fun ω => Z ω root₂) +
        g ^ 2 * gaussianCovariance P (fun ω => Z ω root₂)
          (fun ω => Z ω root₁) +
        g ^ 2 * gaussianVariance P (fun ω => Z ω root₂) := by
    simp_rw [hcoef]
    simp [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_ite_eq', gaussianVariance]
    ring
  have hexp (ω : Ω) :
      (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
          (fun ω => Z ω root₁) +
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
          (fun ω => Z ω root₂))) =
        g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
          (fun ω => Z ω root₂) +
          ((∑ i, tilt i * Z ω i) -
            (∑ i, ∑ j, tilt i * gaussianCovariance P
              (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2) := by
    rw [hlin, hquad, show gaussianCovariance P (fun ω => Z ω root₁)
        (fun ω => Z ω root₂) = gaussianCovariance P
          (fun ω => Z ω root₂) (fun ω => Z ω root₁) by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => by ring)]
    ring
  trans ∫⁻ ω, ENNReal.ofReal (Real.exp
    (g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
      (fun ω => Z ω root₂))) *
    (ENNReal.ofReal (Real.exp
      ((∑ i, tilt i * Z ω i) -
        (∑ i, ∑ j, tilt i * gaussianCovariance P
          (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) * B ω) ∂P
  · trans ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
          (fun ω => Z ω root₁)) +
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
          (fun ω => Z ω root₂)))) * B ω ∂P
    · apply lintegral_congr_ae
      exact ae_of_all _ (fun ω => by
        have hmul : ENNReal.ofReal (Real.exp
            (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
              (fun ω => Z ω root₁))) *
            ENNReal.ofReal (Real.exp
              (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
                (fun ω => Z ω root₂))) =
            ENNReal.ofReal (Real.exp
              ((g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
                (fun ω => Z ω root₁)) +
              (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
                (fun ω => Z ω root₂)))) := by
          rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
        grind)
    apply lintegral_congr_ae
    exact ae_of_all _ (fun ω => by
      change _ * _ = _
      rw [hexp, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      ac_rfl)
  rw [lintegral_const_mul' _ _ (by simp)]

/-- A sharper double-root barrier tail when the coarse variance and covariance errors are a small
fraction of the scale. The exponent approaches the sharp Chernoff rate
`(2g-a)^2 k / 2` as `η` tends to zero. -/
theorem finite_gaussian_tilt_double_root_good_barrier_rate_of_small_error
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z)
    (coarse root₁ root₂ : ι) (k g a C η : ℝ)
    (hg : 0 < g) (hga : a < 2 * g) (hk : 0 < k)
    (hη : 0 < η) (hη1 : η < 1)
    (hCsmall : C ≤ η * k)
    (hoffset : 2 * g * C + 1 ≤ η * (2 * g - a) * k)
    (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C)
    (hcov₁ : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₁) - k| ≤ C)
    (hcov₂ : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₂) - k| ≤ C)
    (h₁₂ : root₁ ≠ root₂) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
          (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
            gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
            twoRootTilt root₁ root₂ g j) / 2)) *
      (Set.indicator {ω | Z ω coarse ≤ a * k}
        (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
      ENNReal.ofReal (Real.exp
        (-((1 - η) ^ 2 * (2 * g - a) ^ 2 * k / (2 * (1 + η))))) := by
  classical
  let tilt := twoRootTilt root₁ root₂ g
  let m := ∑ i, gaussianCovariance P (fun ω => Z ω coarse)
    (fun ω => Z ω i) * tilt i
  have hm : m = g * gaussianCovariance P (fun ω => Z ω coarse)
        (fun ω => Z ω root₁) +
      g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₂) := by
    dsimp only [m]
    conv_lhs => equals ∑ i, ((if i = root₁ then gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω i) * g else 0) +
      (if i = root₂ then gaussianCovariance P (fun ω => Z ω coarse)
        (fun ω => Z ω i) * g else 0)) =>
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi₁ : i = root₁
      · subst i
        change gaussianCovariance P (fun ω => Z ω coarse)
            (fun ω => Z ω root₁) *
            (if root₁ = root₁ then g else if root₁ = root₂ then g else 0) =
          _
        simp [h₁₂]
      · by_cases hi₂ : i = root₂
        · subst i
          change gaussianCovariance P (fun ω => Z ω coarse)
              (fun ω => Z ω root₂) *
              (if root₂ = root₁ then g else if root₂ = root₂ then g else 0) =
            _
          simp [hi₁]
        · simp [tilt, twoRootTilt, hi₁, hi₂]
    rw [Finset.sum_add_distrib]
    simp
    ring
  have hcov₁lower : k - C ≤ gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₁) := by grind
  have hcov₂lower : k - C ≤ gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₂) := by grind
  have hmLower : 2 * g * k - 2 * g * C ≤ m := by
    rw [hm]
    linarith only [(mul_le_mul_of_nonneg_left hcov₁lower hg.le), (mul_le_mul_of_nonneg_left hcov₂lower hg.le)]
  have hvarLower : k - C ≤ gaussianVariance P (fun ω => Z ω coarse) := by
    grind
  have hvarUpper : gaussianVariance P (fun ω => Z ω coarse) ≤ (1 + η) * k := by
    have h := (abs_le.mp hvar).2
    linarith only [h, hCsmall]
  have hv : 0 < gaussianVariance P (fun ω => Z ω coarse) := by
    have hηk := mul_lt_mul_of_pos_right hη1 hk
    have hCk : C < k := by linarith
    linarith only [hvarLower, hCk]
  have hbarrierGap : (1 - η) * (2 * g - a) * k ≤ m - (a * k + 1) := by
    conv_lhs => equals (2 * g - a) * k - η * (2 * g - a) * k => ring
    linarith only [hmLower, hoffset]
  have hrate : Real.exp (-(m - (a * k + 1)) ^ 2 /
      (2 * gaussianVariance P (fun ω => Z ω coarse))) ≤
      Real.exp (-((1 - η) ^ 2 * (2 * g - a) ^ 2 * k / (2 * (1 + η)))) := by
    have hden : 0 < 2 * gaussianVariance P (fun ω => Z ω coarse) := by positivity
    have hdist0 : 0 ≤ (1 - η) * (2 * g - a) * k := by positivity
    have hquad : (1 - η) ^ 2 * (2 * g - a) ^ 2 * k /
        (2 * (1 + η)) ≤
        (m - (a * k + 1)) ^ 2 /
          (2 * gaussianVariance P (fun ω => Z ω coarse)) := by
      apply (le_div_iff₀ hden).2
      trans ((1 - η) ^ 2 * (2 * g - a) ^ 2 * k /
        (2 * (1 + η))) * (2 * ((1 + η) * k))
      · gcongr
      refine le_of_eq_of_le (b := ((1 - η) * (2 * g - a) * k) ^ 2) ?_ ?_
      · field_simp
      gcongr
    exact Real.exp_le_exp.mpr (by
      rw [neg_div]
      gcongr)
  have hgapTail : a * k + 1 < m := by
    have hpositive : 0 < (1 - η) * (2 * g - a) * k := by positivity
    linarith [hbarrierGap]
  have htilt := finite_gaussian_tilt_barrier_lower_tail_bound P Z hZ tilt coarse
    (a * k + 1) hgapTail hv
  have hclosed (ω : Ω) :
      Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω ≤
        Set.indicator {ω | Z ω coarse < a * k + 1}
          (fun _ => 1) ω := by
    by_cases h : Z ω coarse ≤ a * k
    · have h' : Z ω coarse < a * k + 1 := by linarith
      simp [h, h']
    · simp [h]
  trans ∫⁻ ω, ENNReal.ofReal (Real.exp
    ((∑ i, tilt i * Z ω i) -
      (∑ i, ∑ j, tilt i * gaussianCovariance P
        (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) *
    (Set.indicator {ω | Z ω coarse < a * k + 1}
      (fun _ => (1 : ℝ≥0∞)) ω) ∂P
  · apply lintegral_mono_ae
    exact ae_of_all _ (fun ω => by
      bound)
  trans ENNReal.ofReal (Real.exp
    (-((m - (a * k + 1)) ^ 2 /
      (2 * gaussianVariance P (fun ω => Z ω coarse)))))
  · simpa [neg_div] using htilt
  simpa [neg_div] using ENNReal.ofReal_le_ofReal hrate

/-- A one-coordinate specialization of the finite tilted barrier estimate. -/
theorem finite_gaussian_tilt_coordinate_tail_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (i j : ι)
    (γ b : ℝ)
    (hgap : γ * gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i) < b)
    (hv : 0 < gaussianVariance P (fun ω => Z ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P (fun ω => Z ω i))) *
      (Set.indicator {ω | b < Z ω j} (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
        ENNReal.ofReal (Real.exp
          (-(b - γ * gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i)) ^ 2 /
            (2 * gaussianVariance P (fun ω => Z ω j)))) := by
  classical
  let tilt : ι → ℝ := fun k => if k = i then γ else 0
  have hlin (ω : Ω) : ∑ k, tilt k * Z ω k = γ * Z ω i := by
    simp [tilt]
  have hweight (ω : Ω) : Real.exp
      (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P (fun ω => Z ω i)) =
      Real.exp ((∑ k, tilt k * Z ω k) -
        (∑ k, ∑ l, tilt k * gaussianCovariance P
          (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2) := by
    congr 1
    rw [← hlin ω]
    conv_rhs => arg 2; arg 1; equals γ ^ 2 * gaussianVariance P (fun ω => Z ω i) =>
      simp [tilt, gaussianVariance]
      ring
    ring
  rw [← show ∑ k, gaussianCovariance P (fun ω => Z ω j)
    (fun ω => Z ω k) * tilt k =
      γ * gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i) by
    simp [tilt]
    ring]
  refine le_of_eq_of_le ?_ (finite_gaussian_tilt_barrier_tail_bound P Z hZ tilt j b (by simpa [tilt, mul_comm] using hgap) hv)
  apply lintegral_congr_ae
  exact ae_of_all _ (fun ω => by
    change ENNReal.ofReal (Real.exp
        (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P
          (fun ω' => Z ω' i))) *
      (Set.indicator {ω' | b < Z ω' j}
        (fun _ => (1 : ℝ≥0∞)) ω) =
      _ *
        _
    rw [hweight ω])

/-- Once the barrier slope exceeds the tilted mean slope, Gaussian tails decay exponentially
uniformly when the variance is at most linear in the scale. -/
theorem gaussian_barrier_tail_rate
    (a g C m v k : ℝ)
    (hgap : g < a) (hk : 0 < k)
    (hC : C ≤ (a - g) * k / 2)
    (hmean : m ≤ g * k + C)
    (hv : 0 < v) (hvUpper : v ≤ 2 * k) :
    Real.exp (-((a * k - m) ^ 2) / (2 * v)) ≤
      Real.exp (-((a - g) ^ 2 * k / 16)) := by
  have hquad : (a - g) ^ 2 * k / 16 ≤ (a * k - m) ^ 2 / (2 * v) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      ((a - g) ^ 2 * k / 16) * (2 * v) ≤
          ((a - g) ^ 2 * k / 16) * (4 * k) := by
            apply mul_le_mul_of_nonneg_left
            · linarith
            · positivity
      _ = ((a - g) * k / 2) ^ 2 := by ring
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  apply Real.exp_le_exp.mpr
  grind

/-- A one-root Wick tilt has an exponentially small coarse-scale barrier tail when the tilted
mean and variance differ from their linear scale asymptotics by a bounded amount. This is the
uniform estimate used for the discarded mass in the good/bad circle construction. -/
theorem finite_gaussian_tilt_coarse_barrier_tail_rate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (fine coarse : ι)
    (k g a C : ℝ) (hg : 0 < g) (hga : g < a) (hk : 0 < k)
    (hCk : C < k)
    (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C)
    (hcov : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine) - k| ≤ C)
    (hgapScale : g * C ≤ (a - g) * k / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (g * Z ω fine - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω fine))) *
      (Set.indicator {ω | a * k < Z ω coarse}
        (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
      ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
  have hcovUpper : gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine) ≤ k + C := by
    have := (abs_le.mp hcov).2
    linarith only [this]
  have hmean : g * gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine) ≤ g * k + g * C := by
    nlinarith
  have hbarrierGap : g * gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine) < a * k := by
    have hstrict : g * k + g * C < a * k := by
      nlinarith
    linarith only [hmean, hstrict]
  have hvarLower : k - C ≤ gaussianVariance P (fun ω => Z ω coarse) := by
    have := (abs_le.mp hvar).1
    linarith only [this]
  have hvarUpper : gaussianVariance P (fun ω => Z ω coarse) ≤ k + C := by
    have := (abs_le.mp hvar).2
    linarith only [this]
  have hvariancePos : 0 < gaussianVariance P (fun ω => Z ω coarse) := by
    linarith
  have hrate := gaussian_barrier_tail_rate a g _
    _
    _ k hga hk hgapScale hmean
    hvariancePos (by linarith)
  trans ENNReal.ofReal (Real.exp
    (-(a * k - g * gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine)) ^ 2 /
      (2 * gaussianVariance P (fun ω => Z ω coarse))))
  · have htail := finite_gaussian_tilt_coordinate_tail_bound P Z hZ fine coarse
      g (a * k) hbarrierGap hvariancePos
    assumption
  gcongr

/-- The same spatial covariance calculation for a general exponential tail `exp (-θ k)`.
Separating the tail rate from its origin lets the sharp small-error two-root estimate feed into
the spatial power bound without replacing its exponent by a coarser square. -/
theorem good_barrier_kernel_power_bound_of_rate
    (g θ κ C cov k d ρ : ℝ)
    (hθ : 0 ≤ θ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hdρ : d ≤ ρ)
    (hcov : cov ≤ Real.log (1 / ρ) + C)
    (hk : Real.log (1 / ρ) - 1 < k)
    (hκ : 0 ≤ κ) (hgap : g ^ 2 - θ ≤ κ) :
    Real.exp (g ^ 2 * cov) * Real.exp (-θ * k) ≤
      Real.exp (g ^ 2 * C + θ) * d ^ (-κ) := by
  have hlogρ : 0 ≤ Real.log (1 / ρ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hρ).2
    linarith only [hρ1]
  have hinv : 1 / ρ ≤ 1 / d := by
    apply (div_le_div_iff₀ hρ hd).2
    linarith only [hdρ]
  have hlog : Real.log (1 / ρ) ≤ Real.log (1 / d) :=
    Real.log_le_log (by positivity) hinv
  have hcov' := mul_le_mul_of_nonneg_left hcov (sq_nonneg g)
  have hk' : -θ * k ≤ -θ * (Real.log (1 / ρ) - 1) :=
    mul_le_mul_of_nonpos_left (le_of_lt hk) (by linarith)
  have hexponent : g ^ 2 * cov - θ * k ≤
      g ^ 2 * C + θ + κ * Real.log (1 / d) := by
    nlinarith
  refine le_of_eq_of_le (b := Real.exp (g ^ 2 * cov - θ * k)) ?_ ?_
  · rw [← Real.exp_add]
    congr 1
    ring_nf
  refine le_of_le_of_eq (Real.exp_le_exp.mpr hexponent) ?_
  rw [Real.exp_add, Real.rpow_def_of_pos hd]
  simp only [one_div, Real.log_inv]
  congr 1
  ring_nf

/-- A pair of Wick roots restricted to the good coarse barrier has the expected spatial power
bound once the admissible covariance errors are small relative to scale. The two-root tilt tail
and the logarithmic cross-covariance estimate enter separately, matching the good-mass second
moment calculation. -/
theorem finite_gaussian_wick_pair_good_barrier_power_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z)
    (root₁ root₂ coarse : ι) (h₁₂ : root₁ ≠ root₂)
    (g a C η k d ρ κ : ℝ)
    (hg : 0 < g) (hga : a < 2 * g) (hk : 0 < k)
    (hη : 0 < η) (hη1 : η < 1)
    (hCsmall : C ≤ η * k)
    (hoffset : 2 * g * C + 1 ≤ η * (2 * g - a) * k)
    (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C)
    (hcov₁ : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₁) - k| ≤ C)
    (hcov₂ : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₂) - k| ≤ C)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hdρ : d ≤ ρ)
    (hcov : gaussianCovariance P (fun ω => Z ω root₁)
      (fun ω => Z ω root₂) ≤ Real.log (1 / ρ) + C)
    (hfloor : Real.log (1 / ρ) - 1 < k)
    (hκ : 0 ≤ κ)
    (hκrate : g ^ 2 -
      ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₁))) *
      ENNReal.ofReal (Real.exp
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₂))) *
      Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      ENNReal.ofReal (Real.exp (g ^ 2 * C +
        ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) * d ^ (-κ)) := by
  let θ := (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))
  let good := Set.indicator {ω | Z ω coarse ≤ a * k}
    (fun _ => (1 : ℝ≥0∞))
  have hθ : 0 ≤ θ := by positivity
  have htail := finite_gaussian_tilt_double_root_good_barrier_rate_of_small_error
    P Z hZ coarse root₁ root₂ k g a C η hg hga hk hη hη1 hCsmall hoffset
    hvar hcov₁ hcov₂ h₁₂
  have hpair := finite_gaussian_two_root_wick_tilt_integral_identity
    P Z root₁ root₂ h₁₂ g good
  have hkernel := good_barrier_kernel_power_bound_of_rate
    g θ κ C _ k d ρ hθ hρ hρ1 hd hdρ hcov hfloor hκ (by
        assumption)
  have htail' : ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
        (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
          twoRootTilt root₁ root₂ g j) / 2)) * good ω ∂P ≤
      ENNReal.ofReal (Real.exp (-θ * k)) := by
    grind
  have hfactor : ENNReal.ofReal
        (Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
          (fun ω => Z ω root₂))) * ENNReal.ofReal (Real.exp (-θ * k)) ≤
      ENNReal.ofReal (Real.exp (g ^ 2 * C + θ) * d ^ (-κ)) := by
    have hreal := hkernel
    simpa only [← ENNReal.ofReal_mul (Real.exp_nonneg _)] using
      ENNReal.ofReal_le_ofReal hreal
  refine le_of_eq_of_le (b := ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
      (fun ω => Z ω root₁) (fun ω => Z ω root₂))) *
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
        (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
          twoRootTilt root₁ root₂ g j) / 2)) * good ω ∂P) ?_ ?_
  · assumption
  refine le_trans ?_ hfactor
  gcongr

/-- A fixed subcritical charge admits a barrier slope whose two-root power is locally integrable.
This is the scalar parameter choice underlying the good-mass construction. -/
theorem exists_fixed_charge_barrier_parameters (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ a κ : ℝ, γ < a ∧ a < 2 * γ ∧
      κ = γ ^ 2 - (2 * γ - a) ^ 2 / 2 ∧ 0 < κ ∧ κ < 2 := by
  let gap : ℝ := 2 - γ ^ 2 / 2
  let δ : ℝ := min (γ / 2) (gap / (2 * γ + 1))
  have hgap : 0 < gap := by
    dsimp [gap]
    linarith only [(pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero)]
  have hden : 0 < 2 * γ + 1 := by positivity
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos hgap hden)
  have hδγ : δ ≤ γ / 2 := min_le_left _ _
  have hδgap' : (2 * γ + 1) * δ ≤ gap := by
    rw [mul_comm _ _]
    exact (le_div_iff₀ hden).mp (min_le_right _ _)
  have hγδ : γ * δ < gap := by
    linarith
  refine ⟨γ + δ, γ ^ 2 - (2 * γ - (γ + δ)) ^ 2 / 2, ?_, ?_, rfl, ?_, ?_⟩
  · exact lt_add_of_pos_right _ hδpos
  · linarith
  · have hδlt : δ < γ := by linarith
    have hsq : (γ - δ) ^ 2 ≤ γ ^ 2 := by
      bound
    nlinarith
  · conv_lhs => arg 2; arg 1; arg 1; equals γ - δ => ring
    dsimp [gap] at hγδ
    linarith only [hγδ, sq_nonneg δ]

end DOZZ.Proofs
