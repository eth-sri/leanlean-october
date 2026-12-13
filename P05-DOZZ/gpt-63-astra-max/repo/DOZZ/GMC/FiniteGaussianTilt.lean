/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public noncomputable section

namespace DOZZ.Proofs

open ENNReal Matrix MeasureTheory ProbabilityTheory
open scoped Distributions Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

/-! Finite-dimensional Gaussian translation from the standard Gaussian density. -/

lemma gaussianReal_tilt (c : ℝ) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) = gaussianReal c 1 := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), gaussianReal_of_var_ne_zero c (by norm_num), ← withDensity_mul volume (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  change gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) = _
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [NNReal.coe_one]
  trans (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1) + (c * x - c ^ 2 / 2))
  · rw [Real.exp_add]
    ring
  ring

lemma lintegral_pi_prod_fin : ∀ n (α : Type*) [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : Fin n → α → ENNReal),
    (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      intro α _ μ _ f hf
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
      let F : α × (Fin n → α) → ENNReal :=
        fun y => f 0 y.1 * ∏ j, f j.succ (y.2 j)
      have htail : Measurable (fun y : Fin n → α => ∏ j, f j.succ (y j)) := by
        apply Finset.measurable_prod
        intro j hj
        exact (hf j.succ).comp (measurable_pi_apply j)
      trans ∫⁻ y, F y ∂μ.prod (Measure.pi (fun _ : Fin n => μ))
      · calc
          _ = ∫⁻ x, F (e x) ∂Measure.pi (fun _ : Fin (n + 1) => μ) := by
                simp [F, e, Fin.prod_univ_succ, Fin.tail]
          _ = _ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).lintegral_map_equiv F e |>.symm
      trans (∫⁻ x, f 0 x ∂μ) * ∫⁻ y, ∏ j, f j.succ (y j) ∂Measure.pi (fun _ : Fin n => μ)
      · simpa only [F] using (lintegral_prod_mul
          (f := f 0)
         
          (hf 0).aemeasurable htail.aemeasurable)
      rw [ih α μ (f ·.succ) (hf ·.succ), Fin.prod_univ_succ]

lemma ennreal_exp_fin_sum {n : ℕ} (b : Fin n → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i, b i)) = ∏ i, ENNReal.ofReal (Real.exp (b i)) := by
  have h : ∀ s : Finset (Fin n),
      ENNReal.ofReal (Real.exp (∑ i ∈ s, b i)) = ∏ i ∈ s, ENNReal.ofReal (Real.exp (b i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
        simp only [Finset.sum_insert his, Finset.prod_insert his, Real.exp_add]
        rw [ENNReal.ofReal_mul (by positivity), ih]
  exact h Finset.univ

lemma pi_gaussian_tilt {n : ℕ} (c : Fin n → ℝ) :
    (Measure.pi (fun _ => gaussianReal 0 1)).withDensity
      (fun x => ENNReal.ofReal (Real.exp ((∑ i, c i * x i) - (∑ i, c i ^ 2) / 2))) =
      Measure.pi (fun i => gaussianReal (c i) 1) := by
  classical
  let base : Fin n → Measure ℝ := fun _ => gaussianReal 0 1
  let tilt : Fin n → ℝ → ENNReal := fun i x => ENNReal.ofReal (Real.exp (c i * x - c i ^ 2 / 2))
  let density : (Fin n → ℝ) → ENNReal := fun x => ENNReal.ofReal (Real.exp ((∑ i, c i * x i) - (∑ i, c i ^ 2) / 2))
  have hdensity (x : Fin n → ℝ) : density x = ∏ i, tilt i (x i) := by
    dsimp [density, tilt]
    conv_lhs => arg 1; arg 1; equals ∑ i, (c i * x i - c i ^ 2 / 2) =>
      simp [Finset.sum_div, Finset.sum_sub_distrib]
    rw [ennreal_exp_fin_sum]
  have htilt_meas (i : Fin n) : Measurable (tilt i) := by
    fun_prop
  refine (Measure.pi_eq ?_).symm
  intro s hs
  rw [withDensity_apply density (MeasurableSet.univ_pi hs)]
  let f : (i : Fin n) → ℝ → ENNReal := fun i => (s i).indicator (tilt i)
  have hf : ∀ i, Measurable (f i) := by
    intro i
    exact (htilt_meas i).indicator (hs i)
  have hpoint (x : Fin n → ℝ) :
      (Set.univ.pi s).indicator (fun x => ∏ i, tilt i (x i)) x = ∏ i, f i (x i) := by
    by_cases hx : ∀ i, x i ∈ s i
    · have hr := Set.mem_univ_pi.mpr hx
      simp [f, hr, hx]
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      have hr : x ∉ Set.univ.pi s := by
        intro h
        exact hi ((Set.mem_univ_pi.mp h) i)
      have hz : ∏ j, f j (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
      simp [f, hr, hz]
  trans ∫⁻ x, (Set.univ.pi s).indicator (fun x => ∏ i, tilt i (x i)) x ∂Measure.pi base
  · rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    apply lintegral_congr_ae
    exact ae_of_all _ (fun x => congrArg ((Set.univ.pi s).indicator · x) (funext hdensity))
  trans ∏ i, ∫⁻ x, f i x ∂gaussianReal 0 1
  · refine Eq.trans ?_ (lintegral_pi_prod_fin n ℝ _ f hf)
    congr 1
    funext x
    exact hpoint x
  apply Finset.prod_congr rfl
  intro i hi
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), gaussianReal_tilt]

lemma stdGaussian_tilt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E)
    (F : E → ENNReal) (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (⟪v, z⟫ - ‖v‖ ^ 2 / 2)) * F z ∂(stdGaussian E) =
      ∫⁻ z, F (z + v) ∂(stdGaussian E) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let B : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => ∑ i, x i • b i
  let c : Fin (Module.finrank ℝ E) → ℝ := fun i => ⟪v, b i⟫
  let base : Fin (Module.finrank ℝ E) → Measure ℝ := fun _ => gaussianReal 0 1
  let density : (Fin (Module.finrank ℝ E) → ℝ) → ENNReal :=
    fun x => ENNReal.ofReal (Real.exp ((∑ i, c i * x i) - (∑ i, c i ^ 2) / 2))
  let shift : (Fin (Module.finrank ℝ E) → ℝ) → (Fin (Module.finrank ℝ E) → ℝ) :=
    fun x i => x i + c i
  have hB : Measurable B := by fun_prop
  have hc (i : Fin (Module.finrank ℝ E)) : c i = ⟪b i, v⟫ := by
    exact real_inner_comm _ _
  have hnorm : ‖v‖ ^ 2 = ∑ i, c i ^ 2 := by
    calc
      ‖v‖ ^ 2 = ‖b.repr v‖ ^ 2 := by simp
      _ = ∑ i, (b.repr v).ofLp i ^ 2 := EuclideanSpace.real_norm_sq_eq _
    simp [c, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have hinner (x : Fin (Module.finrank ℝ E) → ℝ) : ⟪v, B x⟫ = ∑ i, c i * x i := by
    simp [B, c, inner_sum, real_inner_smul_right, mul_comm]
  have hweight (x : Fin (Module.finrank ℝ E) → ℝ) :
      ENNReal.ofReal (Real.exp (⟪v, B x⟫ - ‖v‖ ^ 2 / 2)) = density x := by
    simp [density, hinner, hnorm]
  have hrepr : ∑ i, c i • b i = v := by
    simpa [hc] using b.sum_repr' v
  have hBshift (x : Fin (Module.finrank ℝ E) → ℝ) : B (shift x) = B x + v := by
    simp [B, shift, add_smul, Finset.sum_add_distrib, hrepr]
  have hshift_meas : Measurable shift := by fun_prop
  calc
    ∫⁻ z, ENNReal.ofReal (Real.exp (⟪v, z⟫ - ‖v‖ ^ 2 / 2)) * F z ∂(stdGaussian E)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (⟪v, B x⟫ - ‖v‖ ^ 2 / 2)) * F (B x)
            ∂Measure.pi base := by
              exact lintegral_map (by fun_prop) hB
    _ = ∫⁻ x, F (B x) ∂(Measure.pi base).withDensity density := by
          rw [lintegral_withDensity_eq_lintegral_mul (Measure.pi base) (by fun_prop) (by fun_prop)]
          apply lintegral_congr_ae
          exact ae_of_all _ (fun x => by
            simp_all)
    _ = ∫⁻ x, F (B x) ∂Measure.pi (fun i => gaussianReal (c i) 1) := by conv_lhs => arg 1; equals Measure.pi (fun i => gaussianReal (c i) 1) =>
                                                                          exact pi_gaussian_tilt c
    _ = ∫⁻ x, F (B (shift x)) ∂Measure.pi base := by
          conv_lhs => arg 1; equals (Measure.pi base).map shift =>
            symm
            rw [Measure.pi_map_pi (f := fun i x => x + c i) (fun i => by fun_prop)]
            simp_rw [base, gaussianReal_map_add_const]
            simp only [zero_add]
          exact lintegral_map (hF.comp hB) hshift_meas
    _ = ∫⁻ x, F (B x + v) ∂Measure.pi base := by
          apply lintegral_congr_ae
          exact ae_of_all _ (fun x => congrArg F (hBshift x))
  exact (lintegral_map (hF.comp (measurable_id.add_const v)) hB).symm

lemma multivariateGaussian_tilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (a : EuclideanSpace ℝ ι)
    (F : EuclideanSpace ℝ ι → ENNReal) (hF : Measurable F) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (⟪a, y⟫ - ⟪a, WithLp.toLp 2 (Matrix.mulVec S a.ofLp)⟫ / 2)) * F y
        ∂multivariateGaussian 0 S =
      ∫⁻ y, F (y + WithLp.toLp 2 (Matrix.mulVec S a.ofLp)) ∂multivariateGaussian 0 S := by
  classical
  let A :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let sh := WithLp.toLp 2 (Matrix.mulVec S a.ofLp)
  have hAinner (x z : EuclideanSpace ℝ ι) : ⟪x, A z⟫ = ⟪A x, z⟫ := by
    refine Eq.trans (ContinuousLinearMap.adjoint_inner_left A z x).symm ?_
    rw [((CFC.sqrt_nonneg S).isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℝ))).adjoint_eq]
  have hA2 : A (A a) = sh := by
    ext i
    change (CFC.sqrt S *ᵥ (CFC.sqrt S *ᵥ a.ofLp)) i = (S *ᵥ a.ofLp) i
    rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have hnorm := hA2.symm ▸ Eq.trans (real_inner_self_eq_norm_sq (A a)).symm (hAinner a _).symm
  have hshift (z : EuclideanSpace ℝ ι) : A (z + A a) = A z + sh := by
    rw [map_add, hA2]
  have hstd := stdGaussian_tilt (A a) (fun z => F (A z)) (hF.comp A.continuous.measurable)
  calc
    ∫⁻ y, ENNReal.ofReal (Real.exp (⟪a, y⟫ - ⟪a, sh⟫ / 2)) * F y ∂multivariateGaussian 0 S
        = ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a, A z⟫ - ⟪a, sh⟫ / 2)) * F (A z)
            ∂stdGaussian (EuclideanSpace ℝ ι) := by
              rw [multivariateGaussian]
              simpa using lintegral_map (by fun_prop) A.continuous.measurable
    _ = ∫⁻ z, ENNReal.ofReal (Real.exp (⟪A a, z⟫ - ‖A a‖ ^ 2 / 2)) * F (A z)
            ∂stdGaussian (EuclideanSpace ℝ ι) := by
              apply lintegral_congr_ae
              exact ae_of_all _ (fun z => by
                simp_all)
    _ = ∫⁻ z, F (A (z + A a)) ∂stdGaussian (EuclideanSpace ℝ ι) := hstd
    _ = ∫⁻ z, F (A z + sh) ∂stdGaussian (EuclideanSpace ℝ ι) := by
          apply lintegral_congr_ae
          exact ae_of_all _ (fun z => congrArg F (hshift z))
  rw [multivariateGaussian]
  simpa using (lintegral_map
    (hF.comp (measurable_id.add_const sh)) A.continuous.measurable).symm

lemma coord_mean {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : DOZZ.IsCenteredJointlyGaussian P Z)
    (i : ι) [DecidableEq ι] : ∫ ω, Z ω i ∂P = 0 := by
  let a : ι → ℝ := fun j => if j = i then 1 else 0
  obtain ⟨hmem, ⟨v, hmap⟩⟩ := hZ.2.2 a
  have hmap' : P.map (fun ω => Z ω i) = gaussianReal 0 v := by
    conv_lhs => arg 1; equals (fun ω => ∑ j, a j * Z ω j) =>
      symm
      funext ω
      simp [a]
    rw [hmap]
  trans ∫ x, x ∂gaussianReal 0 v
  · rw [← hmap']
    symm
    exact integral_map (hZ.2.1 i) (hmap' ▸ (memLp_id_gaussianReal 1).integrable (by norm_num)).aestronglyMeasurable
  simp

theorem represent {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : DOZZ.IsCenteredJointlyGaussian P Z) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      P.map (fun ω => WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S ∧
      ∀ i j, S i j = DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
  classical
  let : IsProbabilityMeasure P := hZ.1
  let Y : Ω → EuclideanSpace ℝ ι := fun ω => WithLp.toLp 2 (Z ω)
  have hZae : AEMeasurable Z P := by
    apply AEMeasurable.of_eval
    intro i
    exact hZ.2.1 i
  have hYmeas : AEMeasurable Y P := by
    fun_prop
  have hYgauss : IsGaussian (P.map Y) := by
    refine isGaussian_of_map_eq_gaussianReal ?_
    intro L
    let a : ι → ℝ := fun i => L (EuclideanSpace.basisFun ι ℝ i)
    have hlin : (fun ω => L (Y ω)) = fun ω => ∑ i, a i * Z ω i := by
      funext ω
      rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (Y ω)]
      simp [a, Y, EuclideanSpace.basisFun_repr, mul_comm]
    obtain ⟨_, ⟨v, hmap⟩⟩ := hZ.2.2 a
    refine ⟨0, v, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hYmeas]
    refine Eq.trans ?_ hmap
    congr 1
  let μ := P.map Y
  let b := EuclideanSpace.basisFun ι ℝ
  let S := LinearMap.BilinForm.toMatrix b.toBasis (covarianceBilin μ).toBilinForm
  have hIntCoords : ∀ i, MemLp (Z · i) 2 P := fun i => by
      let a : ι → ℝ := fun j => if j = i then 1 else 0
      have heq : (fun ω => ∑ j, a j * Z ω j) = (fun ω => Z ω i) := by
        funext ω
        simp [a]
      simpa [heq] using (hZ.2.2 a).1
  have hentry (i j : ι) : S i j = DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
    have hcentered := covariance_eq_sub (hIntCoords i) (hIntCoords j)
    rw [coord_mean P Z hZ i, coord_mean P Z hZ j] at hcentered
    simp [S, LinearMap.BilinForm.toMatrix_apply]
    rw [covarianceBilin_apply_basisFun hIntCoords i j]
    simp [hcentered, DOZZ.gaussianCovariance]
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      simp [S, LinearMap.BilinForm.toMatrix_apply, covarianceBilin_comm]
    · intro x
      have hp := (isPosSemidef_covarianceBilin (μ := μ)).nonneg (b.toBasis.equivFun.symm x)
      have heq : x ⬝ᵥ S *ᵥ x = covarianceBilin μ (b.toBasis.equivFun.symm x) (b.toBasis.equivFun.symm x) := by
        rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
        rfl
      simp only [star_trivial]
      exact heq ▸ hp
  have hcov : covarianceBilin μ = covarianceBilin (multivariateGaussian 0 S) := by
    ext x y
    rw [covarianceBilin_multivariateGaussian hS]
    trans (b.toBasis.repr x) ⬝ᵥ S *ᵥ (b.toBasis.repr y)
    · simpa [S] using (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec
        b.toBasis (covarianceBilin μ).toBilinForm x y)
    rfl
  refine ⟨S, hS, ?_, hentry⟩
  let : IsGaussian μ := hYgauss
  refine IsGaussian.ext ?_ hcov
  trans 0
  · have hIdInt : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) μ := by
      let : IsGaussian μ := hYgauss
      exact ProbabilityTheory.IsGaussian.integrable_id
    rw [integral_map hYmeas hIdInt.aestronglyMeasurable]
    have hIntY : Integrable Y P := by
      apply Integrable.of_eval_piLp
      intro i
      simpa [Y] using (hIntCoords i).integrable (by norm_num)
    ext i
    have hp := (EuclideanSpace.proj i).integral_comp_comm hIntY
    simp only [PiLp.proj_apply] at hp
    change (∫ ω, Y ω ∂P).ofLp i = 0
    rw [← hp]
    simpa [Y] using coord_mean P Z hZ i
  simp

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
  let aE := WithLp.toLp 2 a
  let sh := WithLp.toLp 2 (S *ᵥ a)
  let F' : EuclideanSpace ℝ ι → ℝ≥0∞ := (F ·.ofLp)
  let weight : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (⟪aE, y⟫ - ⟪aE, sh⟫ / 2)) * F' y
  have hF' := hF.comp (WithLp.measurable_ofLp 2 _)
  have hweight : Measurable weight := by
    fun_prop
  have hY : AEMeasurable Y P := by
    exact (WithLp.measurable_toLp 2 _).aemeasurable.comp_aemeasurable (by
      apply AEMeasurable.of_eval
      intro i
      exact hZ.2.1 i)
  have hlin (ω : Ω) : ⟪aE, Y ω⟫ = ∑ i, a i * Z ω i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, aE, Y, dotProduct, star_trivial, mul_comm]
  have hvariance :
      ⟪aE, sh⟫ = ∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
        (fun ω => Z ω i) (fun ω => Z ω j) * a j := by
    trans ∑ i, ∑ j, a i * S i j * a j
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [aE, sh, star_trivial, dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [hEntry]
  have hshift (y : EuclideanSpace ℝ ι) :
      F' (y + sh) = F (fun i => y.ofLp i +
        ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j) := by
    apply congrArg F
    funext i
    simp [sh, Matrix.mulVec, hEntry, dotProduct, mul_comm]
  calc
    _ = ∫⁻ ω, weight (Y ω) ∂P := by
      grind
    _ = ∫⁻ y, weight y ∂P.map Y := (lintegral_map' hweight.aemeasurable hY).symm
    _ = ∫⁻ y, weight y ∂multivariateGaussian 0 S := by rw [hLaw]
    _ = ∫⁻ y, F' (y + sh) ∂multivariateGaussian 0 S := by
      exact multivariateGaussian_tilt S hS _
        _ (hF.comp (WithLp.measurable_ofLp 2 _))
    _ = ∫⁻ y, F' (y + sh) ∂P.map Y := by rw [hLaw]
    _ = ∫⁻ ω, F' (Y ω + sh) ∂P :=
      lintegral_map' (hF'.comp (measurable_id.add_const sh)).aemeasurable hY
  apply lintegral_congr_ae
  exact ae_of_all _ (fun ω => hshift _)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory
open scoped Distributions NNReal Topology

/-! Pointwise calculus for the finite-chaos Kahane interpolation path. -/

/-- The Wick-normalized finite chaos mass along the independent Gaussian interpolation path. -/
def kahaneInterpolatedMass
    {ΩX ΩY ι : Type*} [Fintype ι]
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (vX vY a : ι → ℝ) (γ t : ℝ) (ω : ΩX × ΩY) : ℝ :=
  ∑ i, a i * Real.exp
    (γ * (Real.sqrt t * X ω.1 i + Real.sqrt (1 - t) * Y ω.2 i) -
      γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i))

/-- At an interior interpolation time, the derivative of the finite chaos mass is the sum of the
coordinate derivatives, including the derivative of the Wick variance normalization. -/
theorem kahaneInterpolatedMass_hasDerivAt
    {ΩX ΩY ι : Type*} [Fintype ι]
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (vX vY a : ι → ℝ) (γ t : ℝ) (ω : ΩX × ΩY)
    (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => kahaneInterpolatedMass X Y vX vY a γ s ω)
      (∑ i, a i * Real.exp
        (γ * (Real.sqrt t * X ω.1 i + Real.sqrt (1 - t) * Y ω.2 i) -
          γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i)) *
        (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
          γ ^ 2 / 2 * (vX i - vY i))) t := by
  classical
  have hB : HasDerivAt (fun s => Real.sqrt (1 - s))
      (-1 / (2 * Real.sqrt (1 - t))) t := by
    have ht1pos : 0 < 1 - t := by linarith
    have hinner : HasDerivAt (1 - ·) (-1) t := by
      convert (hasDerivAt_const t 1).sub (hasDerivAt_id t) using 1
      · rfl
      · ring
    convert (Real.hasDerivAt_sqrt (ne_of_gt ht1pos)).comp t hinner using 1
    · ext s
      rfl
    · ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i hi => by
    let E : ℝ → ℝ := fun s =>
      γ * (Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i) -
        γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i)
    have hfield : HasDerivAt
        (fun s => Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i)
        (X ω.1 i / (2 * Real.sqrt t) -
          Y ω.2 i / (2 * Real.sqrt (1 - t))) t := by
      convert ((Real.hasDerivAt_sqrt (ne_of_gt ht)).const_mul (X ω.1 i)).add (hB.const_mul (Y ω.2 i)) using 1
      · ac_rfl
      · ring
    have hvar : HasDerivAt (fun s => s * vX i + (1 - s) * vY i)
        (vX i - vY i) t := by
      convert (hasDerivAt_id t).const_mul (vX i) |>.add
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t) |>.const_mul (vY i))
        using 1
      · ext s
        change _ =
          vX i * s + vY i * (1 - s)
        ring
      · ring
    exact ((Real.hasDerivAt_exp (E t)).comp t (by
      dsimp [E]
      convert (hfield.const_mul γ).sub (hvar.const_mul (γ ^ 2 / 2)) using 1)).const_mul (a i))
  convert hsum using 1
  · rfl
  · apply Finset.sum_congr rfl
    intro i hi
    ring

/-- One Wick weight and the full finite chaos sum as deterministic functions of a field vector. -/
def finiteChaosVectorWeight {ι : Type*}
    (a v : ι → ℝ) (γ : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  a i * Real.exp (γ * x i - γ ^ 2 / 2 * v i)

def finiteChaosVectorMass {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, finiteChaosVectorWeight a v γ x i

/-- Directional differentiation of one Wick weight times the scalar test derivative. The result
is the covariance-contraction form needed when Gaussian IBP shifts the whole field vector. -/
theorem finiteChaosVectorTestWeight_directional_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ : ℝ) (F' F'' : ℝ → ℝ)
    (hF' : ∀ z, HasDerivAt F' (F'' z) z)
    (x d : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt
      (fun s => finiteChaosVectorWeight a v γ (fun j => x j + s * d j) i *
        F' (finiteChaosVectorMass a v γ (fun j => x j + s * d j)))
      (∑ j, d j *
        (γ * (if i = j then
          finiteChaosVectorWeight a v γ (fun k => x k + t * d k) i *
            F' (finiteChaosVectorMass a v γ (fun k => x k + t * d k)) else 0) +
          γ * finiteChaosVectorWeight a v γ (fun k => x k + t * d k) i *
            finiteChaosVectorWeight a v γ (fun k => x k + t * d k) j *
              F'' (finiteChaosVectorMass a v γ (fun k => x k + t * d k)))) t := by
  classical
  let z : ℝ → ι → ℝ := fun s j => x j + s * d j
  have hz (j : ι) : HasDerivAt (z · j) (d j) t := by
    convert ((hasDerivAt_id t).const_mul (d j)).add
      (hasDerivAt_const t (x j)) using 1
    · ext s
      change x j + s * d j = d j * s + x j
      ring
    · ring
  have hweight (j : ι) : HasDerivAt
      (fun s => finiteChaosVectorWeight a v γ (z s) j)
      (γ * d j * finiteChaosVectorWeight a v γ (z t) j) t := by
    have hlin : HasDerivAt (γ * z · j - γ ^ 2 / 2 * v j)
        (γ * d j) t := by
      convert ((hz j).const_mul γ).sub
        (hasDerivAt_const t _) using 1
      ring
    convert ((Real.hasDerivAt_exp
      (γ * z t j - γ ^ 2 / 2 * v j)).comp t hlin).const_mul (a j) using 1
    · rfl
    · simp [finiteChaosVectorWeight]
      ring
  have hFcomp : HasDerivAt (fun s => F' (finiteChaosVectorMass a v γ (z s)))
      (F'' (finiteChaosVectorMass a v γ (z t)) *
        (∑ j, γ * d j * finiteChaosVectorWeight a v γ (z t) j)) t :=
    (hF' (finiteChaosVectorMass a v γ (z t))).comp t (by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j hj => by
        exact hweight j)
      simpa [finiteChaosVectorMass, z] using hsum)
  have hprod := (hweight i).mul hFcomp
  convert hprod using 1
  let w : ι → ℝ := finiteChaosVectorWeight a v γ (z t)
  let m : ℝ := finiteChaosVectorMass a v γ (z t)
  calc
    (∑ j, d j *
        (γ * (if i = j then
          finiteChaosVectorWeight a v γ (fun k => x k + t * d k) i *
            F' (finiteChaosVectorMass a v γ (fun k => x k + t * d k)) else 0) +
          γ * finiteChaosVectorWeight a v γ (fun k => x k + t * d k) i *
            finiteChaosVectorWeight a v γ (fun k => x k + t * d k) j *
              F'' (finiteChaosVectorMass a v γ (fun k => x k + t * d k))))
        = (∑ j, d j * (γ * (if i = j then w i * F' m else 0))) +
          ∑ j, d j * (γ * w i * w j * F'' m) := by
          simp [w, m, z, mul_add, Finset.sum_add_distrib]
    _ = γ * d i * w i * F' m +
          (γ * w i * F'' m) * ∑ j, d j * w j := by conv_lhs => arg 1; equals γ * d i * w i * F' m =>
                                                     rw [Finset.sum_eq_single i]
                                                     · simp [w, m]
                                                       ring
                                                     · grind
                                                     · simp
                                                   rw [show (∑ j, d j * (γ * w i * w j * F'' m)) =
                                                       (γ * w i * F'' m) * ∑ j, d j * w j by
                                                     rw [Finset.mul_sum]
                                                     apply Finset.sum_congr rfl
                                                     intro j hj
                                                     ring]
    _ = γ * d i * w i * F' m +
          w i * (F'' m * ∑ j, γ * d j * w j) := by
          conv_rhs => arg 2; arg 2; arg 2; equals γ * ∑ j, d j * w j =>
            rw [Finset.mul_sum]
            ring
          ring
    _ = γ * d i * finiteChaosVectorWeight a v γ (z t) i *
          F' (finiteChaosVectorMass a v γ (z t)) +
        finiteChaosVectorWeight a v γ (z t) i *
          (F'' (finiteChaosVectorMass a v γ (z t)) *
            ∑ j, γ * d j * finiteChaosVectorWeight a v γ (z t) j) := by
          rfl

/-! First-moment normalization for finite Wick chaos sums. -/

/-- A coordinate of a centered jointly Gaussian vector has the centered Gaussian law whose
variance is its covariance-form diagonal. -/
lemma coordinate_mean_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z) (i : ι) :
    ∃ v : ℝ≥0, P.map (fun ω => Z ω i) = gaussianReal (0 : ℝ) v ∧
      (∫ ω, Z ω i ∂P) = 0 ∧ gaussianVariance P (fun ω => Z ω i) = (v : ℝ) := by
  classical
  have coordinate_law : ∃ v : ℝ≥0, P.map (fun ω => Z ω i) = gaussianReal (0 : ℝ) v := by
    classical
    let e : ι → ℝ := Pi.single i 1
    obtain ⟨v, hv⟩ := (hZ.2.2 e).2
    refine ⟨v, ?_⟩
    have hsum : (fun ω => ∑ j, e j * Z ω j) = fun ω => Z ω i := by
      funext ω
      simp [e, Pi.single_apply]
    simpa [hsum] using hv
  obtain ⟨v, hmap⟩ := coordinate_law
  let Zi : Ω → ℝ := (Z · i)
  have hZi : AEMeasurable Zi P := hZ.2.1 i
  have hIdMap : Integrable id (P.map Zi) := hmap ▸ ProbabilityTheory.IsGaussian.integrable_id
  have hmean : (∫ ω, Zi ω ∂P) = 0 := by
    calc
      ∫ ω, Zi ω ∂P = ∫ x, x ∂P.map Zi := (integral_map hZi hIdMap.aestronglyMeasurable).symm
      _ = 0 := by rw [hmap, integral_id_gaussianReal]
  have hvarMap := variance_map aemeasurable_id hZi
  have hvarP : Var[Zi; P] = v := by
    change P.map Zi = _ at hmap
    rw [hmap, variance_id_gaussianReal] at hvarMap
    exact hvarMap.symm
  have hvarEq : Var[Zi; P] = gaussianVariance P Zi := by
    rw [variance_eq_integral hZi, hmean, gaussianVariance, gaussianCovariance]
    congr 1
    funext ω
    simp [pow_two]
  grind

/-- Each coordinate Wick exponential is integrable and has expectation one. -/
theorem wick_exponential_integrable_expectation
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (i : ι) (γ : ℝ) :
    Integrable (fun ω => Real.exp (γ * Z ω i - γ ^ 2 / 2 *
      gaussianVariance P (fun ω => Z ω i))) P ∧
      (∫ ω, Real.exp (γ * Z ω i - γ ^ 2 / 2 *
        gaussianVariance P (fun ω => Z ω i)) ∂P) = 1 := by
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P Z hZ i
  let Zi := (Z · i)
  have hZi := hZ.2.1 i
  have hExpMap := hmap ▸ integrable_exp_mul_gaussianReal γ
  have hWick : Integrable
      (fun ω => Real.exp (γ * Zi ω - γ ^ 2 / 2 * gaussianVariance P Zi)) P := by
    convert Integrable.const_mul (by
      simpa only [Function.comp_def] using
        (integrable_map_measure hExpMap.aestronglyMeasurable hZi).mp hExpMap) (Real.exp (-(γ ^ 2 / 2 * gaussianVariance P Zi))) using 1
    ext ω
    conv_lhs => arg 1; equals -(γ ^ 2 / 2 * gaussianVariance P Zi) + γ * Zi ω => ring
    rw [Real.exp_add]
  refine ⟨hWick, ?_⟩
  calc
    ∫ ω, Real.exp (γ * Zi ω - γ ^ 2 / 2 * gaussianVariance P Zi) ∂P
        = ∫ ω, Real.exp (γ * Zi ω) *
            Real.exp (-(γ ^ 2 / 2 * gaussianVariance P Zi)) ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          conv_lhs => arg 1; equals -(γ ^ 2 / 2 * gaussianVariance P Zi) + γ * Zi ω => ring
          rw [← Real.exp_add]
          congr 1
          ring
    _ = (∫ ω, Real.exp (γ * Zi ω) ∂P) *
          Real.exp (-(γ ^ 2 / 2 * gaussianVariance P Zi)) := integral_mul_const _ _
    _ = Real.exp (v * γ ^ 2 / 2 - γ ^ 2 / 2 * v) := by
          conv_lhs => arg 1; equals Real.exp (v * γ ^ 2 / 2) =>
            refine Eq.trans rfl ?_
            refine Eq.trans (congrFun (mgf_id_map hZi) γ).symm ?_
            change P.map Zi = _ at hmap
            rw [hmap, mgf_id_gaussianReal]
            simp
          rw [hvar, ← Real.exp_add]
          rfl
  conv_lhs => arg 1; equals 0 => ring
  rw [Real.exp_zero]

/-- The normalized exponential also has extended expectation one. This is the pointwise
Tonelli input for the intensity of a finite-cutoff chaos measure. -/
theorem wick_exponential_lintegral_expectation
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (i : ι) (γ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Z ω i - γ ^ 2 / 2 *
      gaussianVariance P (fun ω => Z ω i))) ∂P = 1 := by
  have h := wick_exponential_integrable_expectation P Z hZ i γ
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all _ fun ω => Real.exp_nonneg _), h.2]
  simp

/-- The normalized exponential at each coordinate has expectation one, so a finite chaos sum has
the deterministic first moment given by its total weight. -/
theorem finiteChaosMass_integral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (a : ι → ℝ) (γ : ℝ) :
    Integrable (fun ω => finiteChaosMass P Z a γ ω) P ∧
      (∫ ω, finiteChaosMass P Z a γ ω ∂P) = ∑ i, a i := by
  classical
  let term : ι → Ω → ℝ := fun i ω => a i * Real.exp
    (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P (fun ω => Z ω i))
  have hterm : ∀ i, Integrable (term i) P := by
    intro i
    exact (wick_exponential_integrable_expectation P Z hZ i γ).1.const_mul _
  have hsumInt : Integrable (fun ω => ∑ i, term i ω) P := by
    fun_prop
  have hmass : finiteChaosMass P Z a γ = fun ω => ∑ i, term i ω := by
    funext ω
    simp [finiteChaosMass, term]
  refine ⟨hmass ▸ hsumInt, ?_⟩
  rw [hmass, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [show term i = fun ω => a i * Real.exp
          (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P (Z · i)) from rfl,
      integral_const_mul, (wick_exponential_integrable_expectation P Z hZ i γ).2]
    simp
  · intro i hi
    fun_prop

/-! Uniform bounds for the Gaussian-coordinate derivatives of finite-chaos Laplace tests. -/

/-- The first scaled exponential moment is bounded on the nonnegative half-line. -/
lemma mul_exp_neg_le_one {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  have hxe : x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hmul := mul_le_mul_of_nonneg_right hxe (le_of_lt (Real.exp_pos (-x)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  exact hmul

/-- The second scaled exponential moment is bounded uniformly as well. -/
lemma sq_mul_exp_neg_le_four {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * Real.exp (-x) ≤ 4 := by
  let y := x / 2
  have hy : 0 ≤ y := by positivity
  have hye : y ≤ Real.exp y := by
    linarith [Real.add_one_le_exp y]
  have hsq : y ^ 2 ≤ Real.exp y * Real.exp y := by
    nlinarith
  have hexp : Real.exp y * Real.exp y = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbound : x ^ 2 ≤ 4 * Real.exp x := by
    grind
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt (Real.exp_pos (-x)))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Each nonnegative Wick weight is bounded by the total finite-chaos mass. -/
lemma finiteChaosVectorWeight_le_mass
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : ι → ℝ) (i : ι) :
    0 ≤ finiteChaosVectorWeight a v γ x i ∧
      finiteChaosVectorWeight a v γ x i ≤ finiteChaosVectorMass a v γ x := by
  classical
  have hweight : ∀ j, 0 ≤ finiteChaosVectorWeight a v γ x j := by
    intro j
    exact mul_nonneg (ha j) (Real.exp_nonneg _)
  constructor
  · exact hweight i
  · unfold finiteChaosVectorMass
    rw [← Finset.add_sum_erase Finset.univ (fun j => finiteChaosVectorWeight a v γ x j)
      (Finset.mem_univ i)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => hweight j)

/-- The finite-chaos mass is nonnegative when all coefficients are nonnegative. -/
lemma finiteChaosVectorMass_nonneg
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) (ha : ∀ i, 0 ≤ a i) (x : ι → ℝ) :
    0 ≤ finiteChaosVectorMass a v γ x := by
  classical
  exact Finset.sum_nonneg fun i hi => mul_nonneg (ha i) (Real.exp_nonneg _)

/-- A Wick weight times the derivative of a Laplace test is uniformly bounded, independently of
the field coordinate. -/
lemma finiteChaos_laplace_first_weight_bound
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ s : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (x : ι → ℝ) (i : ι) :
    ‖finiteChaosVectorWeight a v γ x i *
      (-s * Real.exp (-s * finiteChaosVectorMass a v γ x))‖ ≤ 1 := by
  have hmass := finiteChaosVectorWeight_le_mass a v γ ha x i
  have hmul' :
      s * finiteChaosVectorWeight a v γ x i *
        Real.exp (-s * finiteChaosVectorMass a v γ x) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass.2 hs)
      (le_of_lt (Real.exp_pos (-s * finiteChaosVectorMass a v γ x)))) ?_
    conv_lhs => arg 2; arg 1; equals -(s * finiteChaosVectorMass a v γ x) => ring
    exact mul_exp_neg_le_one
  simpa [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hmass.1,
    abs_of_nonneg hs, abs_of_nonneg, mul_assoc, mul_left_comm,
    mul_comm] using hmul'

/-- The product of two Wick weights times the second derivative of a Laplace test is bounded by
four, uniformly over all field coordinates. -/
lemma finiteChaos_laplace_second_weight_bound
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ s : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (x : ι → ℝ) (i j : ι) :
    ‖finiteChaosVectorWeight a v γ x i * finiteChaosVectorWeight a v γ x j *
      (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))‖ ≤ 4 := by
  have hmass := finiteChaosVectorWeight_le_mass a v γ ha x i
  have hmassj := finiteChaosVectorWeight_le_mass a v γ ha x j
  have hm := finiteChaosVectorMass_nonneg a v γ ha x
  have hprod :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmass.2 hs) (mul_le_mul_of_nonneg_left hmassj.2 hs) (mul_nonneg hs hmassj.1) (mul_nonneg hs hm)
  have hpow' :
      (s * finiteChaosVectorMass a v γ x) ^ 2 *
        Real.exp (-s * finiteChaosVectorMass a v γ x) ≤ 4 := by
    conv_lhs => arg 2; arg 1; equals -(s * finiteChaosVectorMass a v γ x) => ring
    exact sq_mul_exp_neg_le_four (mul_nonneg hs hm)
  have hbound :
      (s * finiteChaosVectorWeight a v γ x i) *
        (s * finiteChaosVectorWeight a v γ x j) *
          Real.exp (-s * finiteChaosVectorMass a v γ x) ≤ 4 := by
    trans (s * finiteChaosVectorMass a v γ x) ^ 2 *
      Real.exp (-s * finiteChaosVectorMass a v γ x)
    · bound
    convert hpow' using 1
  have hnorm :
      ‖finiteChaosVectorWeight a v γ x i * finiteChaosVectorWeight a v γ x j *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))‖ =
      (s * finiteChaosVectorWeight a v γ x i) *
        (s * finiteChaosVectorWeight a v γ x j) *
          Real.exp (-s * finiteChaosVectorMass a v γ x) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hmass.1 hmassj.1)
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))]
    ring
  bound

/-- The coordinate derivative of a Laplace score is uniformly bounded. This is the concrete
growth estimate needed to discharge the Gaussian Stein domination hypotheses for Laplace tests. -/
theorem finiteChaos_laplace_score_derivative_norm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ s : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (x : ι → ℝ) (i j : ι) :
    ‖γ * (if i = j then finiteChaosVectorWeight a v γ x i *
        (-s * Real.exp (-s * finiteChaosVectorMass a v γ x)) else 0) +
      γ * finiteChaosVectorWeight a v γ x i *
        finiteChaosVectorWeight a v γ x j *
          (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))‖ ≤
      5 * |γ| := by
  have hadd := norm_add_le
    (γ * (if i = j then finiteChaosVectorWeight a v γ x i *
        (-s * Real.exp (-s * finiteChaosVectorMass a v γ x)) else 0))
    (γ * finiteChaosVectorWeight a v γ x i *
      finiteChaosVectorWeight a v γ x j *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x)))
  have hmul1 :
      ‖γ * (if i = j then finiteChaosVectorWeight a v γ x i *
          (-s * Real.exp (-s * finiteChaosVectorMass a v γ x)) else 0)‖ ≤ |γ| := by
    rw [norm_mul, Real.norm_eq_abs]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
      by_cases hij : i = j
      · subst j
        simpa using finiteChaos_laplace_first_weight_bound a v γ s ha hs x i
      · simp [hij]) (abs_nonneg γ)) ?_
    ring
  have hmul2 :
      ‖γ * finiteChaosVectorWeight a v γ x i *
          finiteChaosVectorWeight a v γ x j *
            (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))‖ ≤ 4 * |γ| := by
    conv_lhs => arg 1; equals γ * (finiteChaosVectorWeight a v γ x i *
      finiteChaosVectorWeight a v γ x j *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))) =>
      ring
    rw [norm_mul, Real.norm_eq_abs]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (finiteChaos_laplace_second_weight_bound a v γ s ha hs x i j) (abs_nonneg γ)) ?_
    ring
  linarith

/-! Differentiation under expectation for the finite-chaos interpolation path. -/

/-- The pointwise derivative of a scalar test of the Wick-normalized interpolation mass. -/
def kahaneInterpolatedTestDerivative
    {ΩX ΩY ι : Type*} [Fintype ι]
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (vX vY a : ι → ℝ) (γ : ℝ) (F' : ℝ → ℝ)
    (s : ℝ) (ω : ΩX × ΩY) : ℝ :=
  F' (kahaneInterpolatedMass X Y vX vY a γ s ω) *
    ∑ i, a i * Real.exp
      (γ * (Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i) -
        γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i)) *
      (γ * (X ω.1 i / (2 * Real.sqrt s) -
          Y ω.2 i / (2 * Real.sqrt (1 - s))) -
        γ ^ 2 / 2 * (vX i - vY i))

/-- Dominated differentiation of the finite-chaos interpolation expectation at an interior time.
The pointwise derivative is supplied by `kahaneInterpolatedTest_hasDerivAt`; the hypotheses here
are precisely the local measurability, integrability, and common integrable derivative bound used
by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
theorem kahaneInterpolatedExpectation_hasDerivAt
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (vX vY a : ι → ℝ) (γ t ε : ℝ) (F F' : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt F (F' x) x)
    (hε : 0 < ε) (hεleft : ε ≤ t) (hεright : ε ≤ 1 - t)
    (hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun ω : ΩX × ΩY => F (kahaneInterpolatedMass X Y vX vY a γ s ω)) (PX.prod PY))
    (hInt : Integrable
      (fun ω : ΩX × ΩY => F (kahaneInterpolatedMass X Y vX vY a γ t ω)) (PX.prod PY))
    (hDMeas : AEStronglyMeasurable
      (fun ω : ΩX × ΩY => kahaneInterpolatedTestDerivative
        X Y vX vY a γ F' t ω) (PX.prod PY))
    (b : ΩX × ΩY → ℝ) (hb : Integrable b (PX.prod PY))
    (hbound : ∀ᵐ ω ∂(PX.prod PY), ∀ s ∈ Metric.ball t ε,
      ‖kahaneInterpolatedTestDerivative X Y vX vY a γ F' s ω‖ ≤ b ω) :
    HasDerivAt
      (fun s => ∫ ω : ΩX × ΩY,
        F (kahaneInterpolatedMass X Y vX vY a γ s ω) ∂(PX.prod PY))
      (∫ ω : ΩX × ΩY,
        kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY)) t := by
  let I : ℝ → ΩX × ΩY → ℝ := fun s ω =>
    F (kahaneInterpolatedMass X Y vX vY a γ s ω)
  let D : ℝ → ΩX × ΩY → ℝ := fun s ω =>
    kahaneInterpolatedTestDerivative X Y vX vY a γ F' s ω
  have hderiv : ∀ᵐ ω ∂(PX.prod PY), ∀ s ∈ Metric.ball t ε,
      HasDerivAt (I · ω) (D s ω) s := by
    filter_upwards [] with ω s hs
    have hdist : |s - t| < ε := hs
    exact by
      /- Applying a differentiable scalar test to the interpolated finite chaos mass. -/
      have kahaneInterpolatedTest_hasDerivAt :
          HasDerivAt (fun s => F (kahaneInterpolatedMass X Y vX vY a γ s ω))
            (F' (kahaneInterpolatedMass X Y vX vY a γ s ω) *
              ∑ i, a i * Real.exp
                (γ * (Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i) -
                  γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i)) *
                (γ * (X ω.1 i / (2 * Real.sqrt s) -
                    Y ω.2 i / (2 * Real.sqrt (1 - s))) -
                  γ ^ 2 / 2 * (vX i - vY i))) s := by
        exact (hF (kahaneInterpolatedMass X Y vX vY a γ s ω)).comp s (kahaneInterpolatedMass_hasDerivAt X Y vX vY a γ s ω (by
                have := (abs_lt.mp hdist).1
                linarith) (by
                have := (abs_lt.mp hdist).2
                linarith))
      simpa [I, D, kahaneInterpolatedTestDerivative] using
        (kahaneInterpolatedTest_hasDerivAt)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hε) hMeas (by assumption) (by assumption) (by assumption) hb hderiv
  exact hdom.2

/-! Algebraic cancellation in the finite Gaussian interpolation derivative. -/

/-- Entrywise covariance order and nonnegative chaos Hessian make the interpolation derivative
nonpositive when the path runs from `Y` at zero to `X` at one. -/
theorem kahaneInterpolation_derivative_nonpos_of_covariance_order
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ t : ℝ) (covX covY : ι → ι → ℝ)
    (A B : ι → ℝ) (H K : ι → ι → ℝ) (D : ι → ℝ)
    (ht : 0 < t) (ht1 : t < 1)
    (hcov : ∀ i j, covX i j ≤ covY i j)
    (hK : ∀ i j, 0 ≤ K i j)
    (hXibp : ∀ i, A i = Real.sqrt t * ∑ j, covX i j * H i j)
    (hYibp : ∀ i, B i = Real.sqrt (1 - t) * ∑ j, covY i j * H i j)
    (hHessian : ∀ i j, H i j = γ ^ 2 * K i j +
      if i = j then γ ^ 2 * D i else 0) :
    (∑ i, A i) / (2 * Real.sqrt t) -
        (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
        γ ^ 2 / 2 * ∑ i, (covX i i - covY i i) * D i ≤ 0 := by
  /- Once the two coordinatewise Gaussian integration-by-parts identities are applied to the
interpolation derivative, the diagonal Hessian term cancels the derivative of the Wick variance.
`hXibp` and `hYibp` are the multivariate IBP outputs; `hHessian` is the chain-rule Hessian of a
scalar test of the Wick chaos mass. -/
  have kahaneInterpolation_diagonal_cancellation :
      (∑ i, A i) / (2 * Real.sqrt t) -
          (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
          γ ^ 2 / 2 * ∑ i, (covX i i - covY i i) * D i =
        γ ^ 2 / 2 * ∑ i, ∑ j, (covX i j - covY i j) * K i j := by
    classical
    have hsqrtT := ne_of_gt (Real.sqrt_pos.2 ht)
    have hsqrtOne : Real.sqrt (1 - t) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (by linarith))
    conv_lhs => lhs; lhs; equals (1 / 2 : ℝ) * ∑ i, ∑ j, covX i j * H i j =>
      conv_lhs => arg 1; equals ∑ i, Real.sqrt t * ∑ j, covX i j * H i j =>
        apply Finset.sum_congr rfl
        grind
      conv_lhs => arg 1; equals Real.sqrt t * ∑ i, ∑ j, covX i j * H i j => rw [Finset.mul_sum]
      field_simp
    conv_lhs => lhs; rhs; equals (1 / 2 : ℝ) * ∑ i, ∑ j, covY i j * H i j =>
      conv_lhs => arg 1; equals ∑ i, Real.sqrt (1 - t) * ∑ j, covY i j * H i j =>
        apply Finset.sum_congr rfl
        grind
      conv_lhs => arg 1; equals Real.sqrt (1 - t) * ∑ i, ∑ j, covY i j * H i j =>
        rw [Finset.mul_sum]
      field_simp
    conv_lhs => lhs; equals (1 / 2 : ℝ) * ((∑ i, ∑ j, covX i j * H i j) -
      (∑ i, ∑ j, covY i j * H i j)) =>
      ring
    conv_lhs => lhs; rhs; equals ∑ i, ∑ j, (covX i j - covY i j) * H i j =>
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    conv_lhs => lhs; rhs; equals γ ^ 2 * ∑ i, ∑ j, (covX i j - covY i j) * K i j +
      γ ^ 2 * ∑ i, ∑ j, (covX i j - covY i j) *
        (if i = j then D i else 0) =>
      calc
        _ = ∑ i, ∑ j, (γ ^ 2 * ((covX i j - covY i j) * K i j) +
            γ ^ 2 * ((covX i j - covY i j) *
              (if i = j then D i else 0))) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              grind
        _ = _ := by
              simp only [Finset.sum_add_distrib]
              simp_rw [← Finset.mul_sum]
    conv_lhs => lhs; rhs; rhs; rhs; equals ∑ i, (covX i i - covY i i) * D i =>
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · grind
      · grind
    ring
  rw [kahaneInterpolation_diagonal_cancellation]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
    apply Finset.sum_nonpos
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcov i j)) (hK i j))

/-- A differentiable interpolation with nonpositive derivative on the interior has the Kahane
endpoint order. This isolates the one-dimensional real-analysis step from the Gaussian IBP proof. -/
theorem kahaneInterpolation_endpoint_le_of_derivative
    (φ d : ℝ → ℝ)
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo 0 1, HasDerivAt φ (d t) t)
    (hsign : ∀ t ∈ Set.Ioo 0 1, d t ≤ 0) :
    φ 1 ≤ φ 0 := by
  exact antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
    (fun t ht => (hderiv t (by simpa using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      exact (hderiv t (by simpa using ht)).deriv ▸ hsign t (by simpa using ht)) (by simp) (by simp) (by norm_num)

/-! One-dimensional Gaussian integration by parts for the standard normal law. -/

/-- Stein's identity for the standard normal law, with the integrability hypotheses required by
integration by parts against its density. -/
theorem gaussianReal_standard_stein
    (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x)
(hgp : Integrable (fun x => g x * (-x * gaussianPDFReal 0 1 x)) volume)
    (hg' : Integrable (fun x => g' x * gaussianPDFReal 0 1 x) volume)
    (hprod : Integrable (fun x => g x * gaussianPDFReal 0 1 x) volume) :
    ∫ x, x * g x ∂gaussianReal 0 1 = ∫ x, g' x ∂gaussianReal 0 1 := by
  have hpdf : ∀ x, HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    intro x
    have hq0 : HasDerivAt ((- (1 / 2 : ℝ)) * · ^ 2)
        ((- (1 / 2)) * (2 * x)) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul (- (1 / 2))) using 1
      · rfl
      · simp
    have hq : HasDerivAt (-· ^ 2 / 2) (-x) x := by
      convert hq0 using 1
      · ring
      · ring
    rw [gaussianPDFReal_def]
    convert ((Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x hq).const_mul (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ using 1 <;>
      simp [mul_assoc, mul_left_comm, mul_comm]
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
    at ⊢
  simp only [smul_eq_mul] at ⊢
  have hpdf_id : ∫ x, g x * (-x * gaussianPDFReal 0 1 x) ∂volume =
      - ∫ x, x * g x * gaussianPDFReal 0 1 x ∂volume := by
    conv_lhs => arg 2; equals fun x => -(x * g x * gaussianPDFReal 0 1 x) =>
      funext x
      ring
    rw [integral_neg]
  trans - ∫ x, g x * (-x * gaussianPDFReal 0 1 x) ∂volume
  · grind
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable
    
    
    (fun x _ => hg x) (fun x _ => hpdf x) hgp hg' hprod]
  trans ∫ x, g' x * gaussianPDFReal 0 1 x ∂volume
  · ring
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end DOZZ.Proofs
