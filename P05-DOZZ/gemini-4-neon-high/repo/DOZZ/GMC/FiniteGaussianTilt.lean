/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.GMC.GaussianCovariance
public import DOZZ.Statements.GMC.IsCenteredJointlyGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Finite-dimensional Gaussian translation from the standard Gaussian density. -/

public section

open MeasureTheory ProbabilityTheory ENNReal Matrix
open scoped Distributions NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace DOZZ.Proofs

lemma lintegral_pi_prod_fin : ∀ n (α : Type*) [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : Fin n → α → ENNReal),
    (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  intro n
  induction n with
  | zero => intro α _ μ _ f _; simp
  | succ n ih =>
    intro α _ μ _ f hf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have htail : Measurable (fun y : Fin n → α => ∏ j, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    calc ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin (n + 1) => μ)
        = ∫⁻ x, (fun y : α × (Fin n → α) => f 0 y.1 * ∏ j, f j.succ (y.2 j)) (e x)
            ∂Measure.pi (fun _ : Fin (n + 1) => μ) :=
          lintegral_congr fun x => by simp [e, Fin.prod_univ_succ, Fin.tail]
      _ = ∫⁻ y, f 0 y.1 * ∏ j, f j.succ (y.2 j) ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) :=
          ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).lintegral_map_equiv
            (fun y : α × (Fin n → α) => f 0 y.1 * ∏ j, f j.succ (y.2 j)) e).symm
      _ = (∫⁻ x, f 0 x ∂μ) * ∫⁻ y, ∏ j, f j.succ (y j) ∂Measure.pi (fun _ : Fin n => μ) :=
          lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable
      _ = ∏ i, ∫⁻ x, f i x ∂μ := by rw [ih α μ _ fun j => hf j.succ, Fin.prod_univ_succ]

lemma coord_mean {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : DOZZ.IsCenteredJointlyGaussian P Z)
    (i : ι) [DecidableEq ι] : ∫ ω, Z ω i ∂P = 0 := by
  obtain ⟨_, ⟨v, hmap⟩⟩ := hZ.2.2 (fun j => if j = i then 1 else 0)
  have hmap' : P.map (fun ω => Z ω i) = gaussianReal 0 v := by simpa using hmap
  calc ∫ ω, Z ω i ∂P = ∫ x, x ∂P.map (fun ω => Z ω i) :=
        (integral_map (hZ.2.1 i) (by rw [hmap']; exact ((memLp_id_gaussianReal 1).integrable le_rfl).aestronglyMeasurable)).symm
    _ = 0 := by rw [hmap']; simp

theorem represent {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : DOZZ.IsCenteredJointlyGaussian P Z) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      P.map (fun ω => WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S ∧
      ∀ i j, S i j = DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
  classical
  let _ : IsProbabilityMeasure P := hZ.1
  let Y : Ω → EuclideanSpace ℝ ι := fun ω => WithLp.toLp 2 (Z ω)
  have hYmeas : AEMeasurable Y P :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable.comp_aemeasurable (AEMeasurable.of_eval fun i => hZ.2.1 i)
  have hYgauss : IsGaussian (P.map Y) := isGaussian_of_map_eq_gaussianReal fun L => by
    let a : ι → ℝ := fun i => L (EuclideanSpace.basisFun ι ℝ i)
    obtain ⟨_, ⟨v, hmap⟩⟩ := hZ.2.2 a
    refine ⟨0, v, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hYmeas, ← hmap]
    congr 1; funext ω
    conv_lhs => rw [Function.comp_apply, ← (EuclideanSpace.basisFun ι ℝ).sum_repr (Y ω)]
    simp [a, Y, EuclideanSpace.basisFun_repr, mul_comm]
  let μ := P.map Y
  let b := EuclideanSpace.basisFun ι ℝ
  let S : Matrix ι ι ℝ := LinearMap.BilinForm.toMatrix b.toBasis (covarianceBilin μ).toBilinForm
  have hIntCoords (i : ι) : MemLp (fun ω => Z ω i) 2 P := by simpa using (hZ.2.2 (fun j => if j = i then 1 else 0)).1
  have hentry (i j : ι) : S i j = DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
    have hc := covariance_eq_sub (hIntCoords i) (hIntCoords j)
    rw [coord_mean P Z hZ i, coord_mean P Z hZ j] at hc
    calc S i j = covarianceBilin μ (b i) (b j) := by simp [S, LinearMap.BilinForm.toMatrix_apply]
      _ = cov[fun ω => Z ω i, fun ω => Z ω j; P] := covarianceBilin_apply_basisFun hIntCoords i j
      _ = _ := by rw [hc]; simp [DOZZ.gaussianCovariance]
  have hS : S.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [S, LinearMap.BilinForm.toMatrix_apply, covarianceBilin_comm], fun x => by
      have heq : x ⬝ᵥ S *ᵥ x = covarianceBilin μ (b.toBasis.equivFun.symm x) (b.toBasis.equivFun.symm x) := by
        rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]; rfl
      rw [star_trivial, heq]; exact (isPosSemidef_covarianceBilin (μ := μ)).nonneg _⟩
  have hmean : ∫ x, x ∂μ = 0 := by
    let _ : IsGaussian μ := hYgauss
    change ∫ x, (id x) ∂P.map Y = 0
    rw [integral_map hYmeas ProbabilityTheory.IsGaussian.integrable_id.aestronglyMeasurable]
    have hIntY : Integrable Y P := Integrable.of_eval_piLp fun i => (hIntCoords i).integrable one_le_two
    ext i
    have hp := (EuclideanSpace.proj i).integral_comp_comm hIntY
    simpa [Y] using hp.symm.trans (coord_mean P Z hZ i)
  have hcov : covarianceBilin μ = covarianceBilin (multivariateGaussian 0 S) := by
    ext x y
    rw [covarianceBilin_multivariateGaussian hS]
    have hrep (z : EuclideanSpace ℝ ι) : (b.toBasis.repr z : ι → ℝ) = z.ofLp :=
      funext fun i => by rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    simpa [S, hrep] using LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec
      b.toBasis (covarianceBilin μ).toBilinForm x y
  let _ : IsGaussian μ := hYgauss
  refine ⟨S, hS, ?_, hentry⟩
  change μ = multivariateGaussian 0 S
  exact IsGaussian.ext (by simp only [id_eq]; rw [hmean]; simp) hcov

/-- Finite Cameron--Martin tilt, proved through the covariance square root and the standard
Gaussian density identity. This proof also covers singular covariance matrices. -/
theorem finite_gaussian_tilt
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (a : ι → ℝ)
    (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω,
      ENNReal.ofReal (Real.exp
        ((∑ i, a i * Z ω i) -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i)
            (fun ω => Z ω j) * a j) / 2)) * F (Z ω) ∂P) =
    ∫⁻ ω, F (fun i => Z ω i +
      ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j) ∂P := by
  classical
  obtain ⟨S, hS, hLaw, hEntry⟩ := represent P Z hZ
  let Y : Ω → EuclideanSpace ℝ ι := fun ω => WithLp.toLp 2 (Z ω)
  let aE : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  let sh : EuclideanSpace ℝ ι := WithLp.toLp 2 (S *ᵥ a)
  let F' : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y => F y.ofLp
  have hF' : Measurable F' := hF.comp (WithLp.measurable_ofLp 2 (ι → ℝ))
  have hY : AEMeasurable Y P :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable.comp_aemeasurable (AEMeasurable.of_eval fun i => hZ.2.1 i)
  have hlin (ω : Ω) : ⟪aE, Y ω⟫ = ∑ i, a i * Z ω i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [aE, Y, dotProduct, mul_comm]
  have hvar : ⟪aE, sh⟫ = ∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [aE, sh, star_trivial, dotProduct, Matrix.mulVec, ← hEntry]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  -- Standard Gaussian tilt on `EuclideanSpace ℝ ι`
  have hstdTilt (v : EuclideanSpace ℝ ι) (G : EuclideanSpace ℝ ι → ENNReal) (hG : Measurable G) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (⟪v, z⟫ - ‖v‖ ^ 2 / 2)) * G z ∂stdGaussian (EuclideanSpace ℝ ι) =
        ∫⁻ z, G (z + v) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
    let B : (Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) → ℝ) → EuclideanSpace ℝ ι := fun x => ∑ i, x i • b i
    let c : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) → ℝ := fun i => ⟪v, b i⟫
    let tilt : Fin _ → ℝ → ENNReal := fun i x => ENNReal.ofReal (Real.exp (c i * x - c i ^ 2 / 2))
    let dens : (Fin _ → ℝ) → ENNReal := fun x => ENNReal.ofReal (Real.exp ((∑ i, c i * x i) - (∑ i, c i ^ 2) / 2))
    have hdens (x : Fin _ → ℝ) : dens x = ∏ i, tilt i (x i) := by
      rw [show dens x = ENNReal.ofReal (Real.exp (∑ i, (c i * x i - c i ^ 2 / 2))) by
        simp [dens, Finset.sum_div, Finset.sum_sub_distrib]]
      have hprod : ∀ s : Finset _, ENNReal.ofReal (Real.exp (∑ i ∈ s, (c i * x i - c i ^ 2 / 2))) =
          ∏ i ∈ s, tilt i (x i) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          rw [Finset.sum_insert his, Finset.prod_insert his, Real.exp_add, ENNReal.ofReal_mul (by positivity), ih]
      exact hprod Finset.univ
    have hpiTilt : (Measure.pi (fun _ : Fin _ => gaussianReal 0 1)).withDensity dens =
        Measure.pi (fun i => gaussianReal (c i) 1) := (Measure.pi_eq fun s hs => by
      rw [withDensity_apply dens (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      calc ∫⁻ x, (Set.univ.pi s).indicator dens x ∂Measure.pi (fun _ => gaussianReal 0 1)
          = ∫⁻ x, ∏ i, (s i).indicator (tilt i) (x i) ∂Measure.pi (fun _ => gaussianReal 0 1) :=
            lintegral_congr fun x => by
              by_cases hx : ∀ i, x i ∈ s i
              · simp [Set.mem_univ_pi.mpr hx, hx, hdens]
              · obtain ⟨i, hi⟩ := not_forall.mp hx
                rw [Set.indicator_of_notMem fun h => hi (Set.mem_univ_pi.mp h i)]
                exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
        _ = ∏ i, ∫⁻ x, (s i).indicator (tilt i) x ∂gaussianReal 0 1 :=
            lintegral_pi_prod_fin _ _ _ _ fun i => (by fun_prop : Measurable (tilt i)).indicator (hs i)
        _ = ∏ i, gaussianReal (c i) 1 (s i) := Finset.prod_congr rfl fun i _ => by
            rw [lintegral_indicator (hs i), ← withDensity_apply (tilt i) (hs i),
              gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero (c i) one_ne_zero,
              ← withDensity_mul volume (measurable_gaussianPDF _ _) (by fun_prop)]
            congr 2; funext x; change gaussianPDF 0 1 x * tilt i x = gaussianPDF (c i) 1 x
            unfold gaussianPDF gaussianPDFReal tilt
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [NNReal.coe_one]
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring).symm
    have hnorm : ‖v‖ ^ 2 = ∑ i, c i ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
      simp [c, OrthonormalBasis.repr_apply_apply, real_inner_comm]
    have hB : Measurable B := by fun_prop
    have hshift : (Measure.pi (fun _ : Fin _ => gaussianReal 0 1)).map (fun x i => x i + c i) =
        Measure.pi (fun i => gaussianReal (c i) 1) := by
      rw [Measure.pi_map_pi (f := fun i x => x + c i) fun _ => by fun_prop]
      simp_rw [gaussianReal_map_add_const, zero_add]
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (⟪v, z⟫ - ‖v‖ ^ 2 / 2)) * G z ∂stdGaussian (EuclideanSpace ℝ ι)
        = ∫⁻ x, dens x * G (B x) ∂Measure.pi (fun _ => gaussianReal 0 1) := by
          rw [stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map (by fun_prop) hB]
          exact lintegral_congr fun x => by simp [dens, B, c, inner_sum, real_inner_smul_right, mul_comm, hnorm]
      _ = ∫⁻ x, G (B x) ∂Measure.pi (fun i => gaussianReal (c i) 1) := by
          rw [← hpiTilt]; exact (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)).symm
      _ = ∫⁻ x, G (B (fun i => x i + c i)) ∂Measure.pi (fun _ => gaussianReal 0 1) := by
          rw [← hshift]; exact lintegral_map (hG.comp hB) (by fun_prop)
      _ = ∫⁻ x, G (B x + v) ∂Measure.pi (fun _ => gaussianReal 0 1) := lintegral_congr fun x => by
          congr 1; simp only [B, add_smul, Finset.sum_add_distrib]
          congr 1; simpa [c, real_inner_comm] using b.sum_repr' v
      _ = _ := by
          rw [stdGaussian_eq_map_pi_orthonormalBasis b]
          exact (lintegral_map (hG.comp (measurable_id.add_const v)) hB).symm
  -- Pull back to `multivariateGaussian 0 S` via `A = √S`
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hAinner (x z : EuclideanSpace ℝ ι) : ⟪x, A z⟫ = ⟪A x, z⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ((CFC.sqrt_nonneg S).isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))).adjoint_eq]
  have hA2 : A (A aE) = sh := by
    ext i; change (CFC.sqrt S *ᵥ (CFC.sqrt S *ᵥ a)) i = (S *ᵥ a) i
    rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have hnormA : ‖A aE‖ ^ 2 = ⟪aE, sh⟫ := by rw [← real_inner_self_eq_norm_sq, ← hAinner, hA2]
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (⟪aE, Y ω⟫ - ⟪aE, sh⟫ / 2)) * F' (Y ω) ∂P :=
        lintegral_congr fun ω => by simp only [F', Y, hlin, hvar]
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (⟪aE, y⟫ - ⟪aE, sh⟫ / 2)) * F' y ∂multivariateGaussian 0 S := by
        rw [← hLaw, lintegral_map' (by fun_prop : Measurable fun y => ENNReal.ofReal (Real.exp (⟪aE, y⟫ - ⟪aE, sh⟫ / 2)) * F' y).aemeasurable hY]
    _ = ∫⁻ z, ENNReal.ofReal (Real.exp (⟪A aE, z⟫ - ‖A aE‖ ^ 2 / 2)) * F' (A z) ∂stdGaussian (EuclideanSpace ℝ ι) := by
        rw [multivariateGaussian]; simp only [zero_add]
        rw [lintegral_map (by fun_prop) A.continuous.measurable]
        exact lintegral_congr fun z => by rw [hAinner, hnormA]
    _ = ∫⁻ z, F' (A z + sh) ∂stdGaussian (EuclideanSpace ℝ ι) := by
        rw [hstdTilt (A aE) (fun z => F' (A z)) (hF'.comp A.continuous.measurable)]
        exact lintegral_congr fun z => by rw [map_add, hA2]
    _ = ∫⁻ y, F' (y + sh) ∂P.map Y := by
        rw [hLaw, multivariateGaussian]; simp only [zero_add]
        exact (lintegral_map (hF'.comp (measurable_id.add_const sh)) A.continuous.measurable).symm
    _ = ∫⁻ ω, F' (Y ω + sh) ∂P := lintegral_map' (hF'.comp (measurable_id.add_const sh)).aemeasurable hY
    _ = _ := lintegral_congr fun ω => by
        change F ((Y ω + sh).ofLp) = _; congr 1; funext i; simp [Y, sh, Matrix.mulVec, hEntry, dotProduct, mul_comm]

end DOZZ.Proofs
