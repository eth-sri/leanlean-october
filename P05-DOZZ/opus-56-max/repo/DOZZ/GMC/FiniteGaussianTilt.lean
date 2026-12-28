module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

public section

open MeasureTheory ProbabilityTheory ENNReal Matrix
open scoped Distributions NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace DOZZ.Proofs

theorem gaussianReal_tilt (c : ℝ) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) = gaussianReal c 1 := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), gaussianReal_of_var_ne_zero c (by norm_num), ← withDensity_mul volume (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  show gaussianPDF .. * ENNReal.ofReal _ = gaussianPDF ..
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [NNReal.coe_one]
  calc
    _ = (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ * (Real.exp (-(x - 0) ^ 2 / (2 * 1)) * Real.exp (c * x - c ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1) + (c * x - c ^ 2 / 2)) := by rw [← Real.exp_add]
    _ = _ := by ring_nf

theorem lintegral_pi_prod_fin : ∀ n α [MeasurableSpace α]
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
      let F (y : α × (Fin n → α)) := f 0 y.1 * ∏ j, f j.succ (y.2 j)
      have hF : Measurable F := by
        fun_prop
      exact ((Eq.trans (by
simp [F, e, Fin.prod_univ_succ, Fin.tail]) ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).lintegral_map_equiv F e |>.symm)).trans (by
simpa using (lintegral_prod_mul
(f := fun x : α => f 0 x)
(g := fun y : Fin n → α => ∏ j, f j.succ (y j))
(by fun_prop) (show Measurable  fun y : Fin n → α => ∏ j, f j.succ (y j)  by fun_prop).aemeasurable))).trans (by simp_all [Fin.prod_univ_succ])

theorem ennreal_exp_fin_sum {n : ℕ} (b : Fin n → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i, b i)) = ∏ i, ENNReal.ofReal (Real.exp (b i)) := by
  have h (s : Finset _) : ENNReal.ofReal (Real.exp (∑ i ∈ s, b i)) = ∏ i ∈ s, ENNReal.ofReal (Real.exp (b i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
        simp only [Finset.sum_insert his, Finset.prod_insert his, Real.exp_add]
        rw [ENNReal.ofReal_mul (by positivity)]
        grind
  grind

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] {ι : Type*}
  [InnerProductSpace ℝ E] [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] {P : Measure Ω}
  [BorelSpace E] {Z : Ω → ι → ℝ} (hZ : DOZZ.IsCenteredJointlyGaussian P Z) {F : E → ENNReal}

theorem stdGaussian_tilt (v : E) (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (⟪v, z⟫ - ‖v‖ ^ 2 / 2)) * F z ∂ stdGaussian E  =
      ∫⁻ z, F (z + v) ∂ stdGaussian E  := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let B (x : Fin (Module.finrank ℝ E) → ℝ) := ∑ i, x i • b i
  let c (i : Fin (Module.finrank ℝ E)) := ⟪v, b i⟫
  let base : Fin (Module.finrank ℝ E) → Measure ℝ := fun _ => gaussianReal 0 1
  let density (x : Fin (Module.finrank ℝ E) → ℝ) := ENNReal.ofReal (Real.exp ( ∑ i, c i * x i  - (∑ i, c i ^ 2) / 2))
  let shift (x : Fin (Module.finrank ℝ E) → ℝ) (i : Fin (Module.finrank ℝ E)) := x i + c i
  have hB : Measurable B := by fun_prop
  have hc i : c i = _ := real_inner_comm ..
  have hinner x : ⟪v, B x⟫ = ∑ i, c i * x i := by
    grind [inner_sum, real_inner_smul_right]
  have hweight x :
      ENNReal.ofReal (Real.exp (⟪v, B x⟫ - ‖v‖ ^ 2 / 2)) = density x := by
    simp [density, hinner x, show ‖v‖ ^ 2 = ∑ i, c i ^ 2 by
        calc
          _ = ‖b.repr v‖ ^ 2 := by simp
          _ = _ := (EuclideanSpace.real_norm_sq_eq _).trans (by grind [OrthonormalBasis.repr_apply_apply])]
  have hrepr : ∑ i, c i • b i = v := by
    simpa [hc] using b.sum_repr' v
  have hBshift x : B (shift x) = B x + v := by
    simp_all [B, shift, add_smul, Finset.sum_add_distrib]
  have htilt : (Measure.pi base).withDensity density = Measure.pi  fun i => gaussianReal (c i) 1  := by
    classical
    let tilt : Fin (Module.finrank ℝ E) → ℝ → ENNReal := fun i x => ENNReal.ofReal (Real.exp (c i * x - c i ^ 2 / 2))
    let density (x : Fin (Module.finrank ℝ E) → ℝ) := ENNReal.ofReal (Real.exp ((∑ i, c i * x i) - (∑ i, c i ^ 2) / 2))
    have hdensity x : density x = ∏ i, tilt i (x i) := by
      dsimp [density, tilt]
      rw [show (∑ i, c i * x i) - (∑ i, c i ^ 2) / 2 = ∑ i, (c i * x i - c i ^ 2 / 2) by
          simp [Finset.sum_div], ennreal_exp_fin_sum]
    refine (Measure.pi_eq   (by
        intro s hs
        rw [withDensity_apply density (MeasurableSet.univ_pi hs)]
        let f : (i : Fin (Module.finrank ℝ E)) → ℝ → ENNReal := fun i => (s i).indicator (tilt i)
        have hpoint x :
            (Set.univ.pi s).indicator (fun x => ∏ i, tilt i (x i)) x = ∏ i, f i (x i) := by
          by_cases hx : ∀ i, x i ∈ s i
          · simp [f, hx]
          · obtain ⟨i, hi⟩ := not_forall.mp hx
            have hz : ∏ j, f j (x j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
            simp_all
        calc
          _ = ∫⁻ x, (Set.univ.pi s).indicator (fun x => ∏ i, tilt i (x i)) x ∂Measure.pi (fun _ => gaussianReal 0 1) := by
                rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
                apply lintegral_congr_ae
                have hd  := funext hdensity
                simp_all
          _ = _ := (Eq.trans (by grind) (lintegral_pi_prod_fin (Module.finrank ℝ E) ℝ (gaussianReal 0 1) f (by measurability))).trans (by grind [lintegral_indicator, withDensity_apply, gaussianReal_tilt]))).symm
  calc
    _ 
        = ∫⁻ x, ENNReal.ofReal (Real.exp (⟪v, B x⟫ - ‖v‖ ^ 2 / 2)) * F (B x)
            ∂Measure.pi base := by
              rw [stdGaussian_eq_map_pi_orthonormalBasis b]
              apply lintegral_map <;> fun_prop
    _ = ∫⁻ x, F (B x) ∂(Measure.pi base).withDensity density := by
          rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
          simp_all
    _ = ∫⁻ x, F (B x) ∂Measure.pi  fun i => gaussianReal (c i) 1  := by grind
    _ = ∫⁻ x, F (B (shift x)) ∂Measure.pi base := by
          rw [← show (Measure.pi base).map shift = Measure.pi  _  by
              rw [Measure.pi_map_pi (f := fun i x => x + c i) fun i => by fun_prop]
              simp [base, gaussianReal_map_add_const]]
          apply lintegral_map <;> fun_prop
    _ = ∫⁻ x, F (B x + v) ∂Measure.pi base := by
          simp_all
    _ = _  := by
          rw [stdGaussian_eq_map_pi_orthonormalBasis b]
          exact (lintegral_map (hF.comp (measurable_id.add_const v)) hB).symm

theorem multivariateGaussian_tilt [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a : EuclideanSpace ℝ ι) {F : EuclideanSpace ℝ ι → ENNReal} (hF : Measurable F) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (⟪a, y⟫ - ⟪a, WithLp.toLp 2 (Matrix.mulVec S a.ofLp)⟫ / 2)) * F y
        ∂multivariateGaussian 0 S =
      ∫⁻ y, F (y + WithLp.toLp 2 (Matrix.mulVec S a.ofLp)) ∂multivariateGaussian 0 S := by
  classical
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let sh  := WithLp.toLp 2 (Matrix.mulVec S a.ofLp)
  have hAinner x z : ⟪x, A z⟫ = ⟪A x, z⟫ := (ContinuousLinearMap.adjoint_inner_left ..).symm.trans (by rw [((CFC.sqrt_nonneg S).isSelfAdjoint.map  toEuclideanCLM ).adjoint_eq])
  have hA2 : A (A a) = sh := by
    ext i
    change (_ *ᵥ  _ *ᵥ a.ofLp ) i = (S *ᵥ a.ofLp) i
    simp [CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have hnorm : ‖A a‖ ^ 2 = ⟪a, sh⟫ := (real_inner_self_eq_norm_sq _).symm.trans ((hAinner ..).symm.trans (by grind))
  calc
    ∫⁻ y, ENNReal.ofReal (Real.exp (⟪a, y⟫ - ⟪a, sh⟫ / 2)) * F y ∂multivariateGaussian 0 S
        = ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a, A z⟫ - ⟪a, sh⟫ / 2)) * F (A z)
            ∂stdGaussian (EuclideanSpace ℝ ι) := by
              rw [multivariateGaussian]
              simp
              apply lintegral_map <;> fun_prop
    _ = ∫⁻ z, F (A z + sh) ∂stdGaussian (EuclideanSpace ℝ ι) := (Eq.trans (by simp_all) (stdGaussian_tilt (A a) (hF.comp A.continuous.measurable))).trans (by simp_all)
    _ = ∫⁻ y, F (y + sh) ∂multivariateGaussian 0 S := by
          rw [multivariateGaussian]
          simp
          exact (lintegral_map 
            (hF.comp (measurable_id.add_const sh)) A.continuous.measurable).symm

include hZ

theorem coord_mean (i : ι) [DecidableEq ι] : ∫ ω, Z ω i ∂P = 0 := by
  let a : ι → ℝ := fun j => if j = i then 1 else 0
  obtain ⟨hmem, ⟨v, hmap⟩⟩ := hZ.2.2 a
  have hsum : (fun ω => ∑ j, a j * Z ω j) = fun ω => Z ω i := by
    funext ω
    simp [a]
  calc
    _ = ∫ x, x ∂P.map  fun ω => Z ω i  := by
      symm
      exact integral_map (hZ.2.1 i) (by fun_prop)
    _ = ∫ x, x ∂gaussianReal 0 v := by grind
    _ = 0 := by simp

theorem represent [DecidableEq ι] :
    ∃ S , S.PosSemidef ∧
      P.map (fun ω => WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S ∧
      ∀ i j, S i j = DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
  classical
  let  := hZ.1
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
      simp [a, Y, mul_comm]
    obtain ⟨_, ⟨v, hmap⟩⟩ := hZ.2.2 a
    exact ⟨0, v, (AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hYmeas).trans (Eq.trans (by congr 1) hmap)⟩
  let μ := P.map Y
  let b := EuclideanSpace.basisFun ι ℝ
  let S  := LinearMap.BilinForm.toMatrix b.toBasis (covarianceBilin μ).toBilinForm
  have hIntCoords : ∀ i, MemLp (fun ω => Z ..) 2 P := fun i => (by
      have hm := (hZ.2.2 fun j => if j = i then 1 else 0).1
      measurability)
  have hentry i j : S i j = DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
    have hbase := covarianceBilin_apply_basisFun hIntCoords i j
    have hcentered := covariance_eq_sub (hIntCoords i) (hIntCoords j)
    rw [coord_mean hZ i, coord_mean hZ j] at hcentered
    aesop
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      simp [S, covarianceBilin_comm]
    · intro x
      have heq : x ⬝ᵥ S *ᵥ x = covarianceBilin μ (b.toBasis.equivFun.symm x) (b.toBasis.equivFun.symm x) := by
        rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
        rfl
      simp_all
  refine ⟨S, hS, ?_, hentry⟩
  let  := hYgauss
  have hmean' : ∫ x, x ∂μ = ∫ x, x ∂multivariateGaussian 0 S := by
    rw [show ∫ x, x ∂μ = 0 by
        have hIdInt : Integrable id μ := by
          let  := hYgauss
          exact ProbabilityTheory.IsGaussian.integrable_id
        change ∫ x, (id x) ∂P.map Y = 0
        rw [integral_map hYmeas hIdInt.aestronglyMeasurable]
        have hIntY : Integrable Y P := by
          apply Integrable.of_eval_piLp
          intro i
          exact (hIntCoords i).integrable (by norm_num)
        ext i
        have hp := (EuclideanSpace.proj i).integral_comp_comm hIntY
        simp at hp
        change (∫ ω, Y ω ∂P).ofLp i = 0
        rw [← hp]
        exact coord_mean hZ i]
    simp
  exact IsGaussian.ext hmean' (by
      ext x y
      rw [covarianceBilin_multivariateGaussian hS]
      exact (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec
                                                                   b.toBasis _ ..).trans (by rfl))

/-- Finite Cameron--Martin tilt, proved through the covariance square root and the standard
Gaussian density identity. This proof also covers singular covariance matrices. -/
theorem finite_gaussian_tilt (a : ι → ℝ) (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) :
     ∫⁻ ω,
      ENNReal.ofReal (Real.exp
        ( ∑ i, a i * Z ω i  -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i)
            (fun ω => Z ω j) * a j) / 2)) * F (Z ω) ∂P  =
    ∫⁻ ω, F  fun i => Z ω i +
      ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j  ∂P := by
  classical
  obtain ⟨S, hS, hLaw, hEntry⟩ := represent hZ
  let Y (ω : Ω) := WithLp.toLp 2 (Z ω)
  let aE  := WithLp.toLp 2 a
  let sh  := WithLp.toLp 2 (S *ᵥ a)
  let F' (y : EuclideanSpace ℝ ι) := F y.ofLp
  let weight (y : EuclideanSpace ℝ ι) := ENNReal.ofReal (Real.exp (⟪aE, y⟫ - ⟪aE, sh⟫ / 2)) * F' y
  have hY : AEMeasurable Y P := by
    have hZae : AEMeasurable Z P := by
      apply AEMeasurable.of_eval
      intro i
      exact hZ.2.1 i
    fun_prop
  have hlin ω : ⟪aE, Y ω⟫ = ∑ i, a i * Z ω i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, aE, Y, dotProduct, mul_comm]
  have hquad : ⟪aE, sh⟫ = ∑ i, ∑ j, a i * S i j * a j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [aE, sh, star_trivial, dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    grind
  have hvariance :
      ⟪aE, sh⟫ = ∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
        (fun ω => Z ω i) (fun ω => Z ω j) * a j := by
    grind
  have hshift y :
      F' (y + sh) = F  fun i => y.ofLp i +
        ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j  := by
    apply congrArg F
    funext i
    simp [sh, Matrix.mulVec, hEntry, dotProduct]
  calc
    _ = ∫⁻ y, weight y ∂multivariateGaussian 0 S := (Eq.trans (by grind) (lintegral_map' (show Measurable weight by fun_prop).aemeasurable hY).symm).trans (by grind)
    _ = ∫⁻ y, F' (y + sh) ∂P.map Y := (multivariateGaussian_tilt hS (WithLp.toLp 2 a) (by fun_prop)).trans (by grind)
    _ = ∫⁻ ω, F  fun i => Z ω i +
        ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j  ∂P := (lintegral_map' (by fun_prop) hY).trans (by grind)

end DOZZ.Proofs
