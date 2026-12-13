module

public import NearlyMinimax.Chebyshev
public import RoughRegime.CombinedAnalytic
public import RoughRegime.ComplexDerivativeBridge
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

noncomputable section
namespace NearlyMinimax

open MvPolynomial
open scoped BigOperators Matrix.Norms.L2Operator
open RoughRegime.Upper RoughRegime.MatrixUpper RoughRegime.MatrixDeterminant
  RoughRegime.CombinedPolynomial RoughRegime.CombinedAnalytic RoughRegime.ComplexDerivativeBridge

abbrev parentInverseVariables (r : ℕ) := Variables r (fun _ : Fin 1 => r)
abbrev incrementVariables (r : ℕ) := parentInverseVariables r ⊕ (Bool × Bool × Fin r)

def parentInverseEntryPolynomial (a b : ℝ) (r m : ℕ) (i j : Fin r) :
    MvPolynomial (parentInverseVariables r) ℝ :=
  truncationEntryPolynomial r (fun _ : Fin 1 => r) a b i j m

def parentInverseErrorConstant (a b : ℝ) (r : ℕ) : ℝ :=
  2 ^ (r + 1) * (intervalGeometricMean a b ^ (r + 1))⁻¹ *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ r * intervalRho a b ^ k

def matrixSimilarity {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [Algebra ℝ 𝕜]
    (Q : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜 →ₐ[ℝ] Matrix n n 𝕜 where
  toFun A := (Q : Matrix n n 𝕜) * A * (↑Q⁻¹ : Matrix n n 𝕜)
  map_one' := by simp
  map_mul' _ _ := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one]; simp

theorem matrixSimilarity_norm_le {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (Q : (Matrix n n 𝕜)ˣ) (A : Matrix n n 𝕜) :
    ‖matrixSimilarity Q A‖ ≤ ‖(Q : Matrix n n 𝕜)‖ * ‖(↑Q⁻¹ : Matrix n n 𝕜)‖ * ‖A‖ :=
  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq (by ring)

def rawNumeratorPolynomial (r : ℕ) (T : Matrix (Fin r) (Fin r) ℝ)
    (response : Bool) (i : Fin r) : MvPolynomial (incrementVariables r) ℝ :=
  rename Sum.inl (Matrix.of fun a b : Fin r => (X (Sum.inr ⟨0, (a, b)⟩) : MvPolynomial (parentInverseVariables r) ℝ)).det *
      X (Sum.inr (false, response, i)) -
    ∑ j, ∑ k, ∑ l,
      rename Sum.inl (X (Sum.inl (i, j)) : MvPolynomial (parentInverseVariables r) ℝ) * C (T j k) *
      rename Sum.inl ((Matrix.of fun a b : Fin r => (X (Sum.inr ⟨0, (a, b)⟩) : MvPolynomial (parentInverseVariables r) ℝ)).adjugate k l) *
      X (Sum.inr (true, response, l))

def numeratorPolynomial (r : ℕ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (i : Fin r) :
    MvPolynomial (incrementVariables r) ℝ :=
  rawNumeratorPolynomial r T false i - C y * rawNumeratorPolynomial r T true i

def incrementEntryPolynomial (r : ℕ) (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (y : ℝ) (m : ℕ) (i : Fin r) : MvPolynomial (incrementVariables r) ℝ :=
  ∑ j, rename Sum.inl (parentInverseEntryPolynomial a b r m i j) * numeratorPolynomial r T y j

def rawIncrementEntryPolynomial (r : ℕ) (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (response : Bool) (m : ℕ) (i : Fin r) : MvPolynomial (incrementVariables r) ℝ :=
  ∑ j, rename Sum.inl (parentInverseEntryPolynomial a b r m i j) * rawNumeratorPolynomial r T response j

def incrementValuation {r : ℕ} (A C : Matrix (Fin r) (Fin r) ℝ)
    (U V : Bool → Fin r → ℝ) : incrementVariables r → ℝ
  | Sum.inl x => entryValuation A (fun _ : Fin 1 => C) x
  | Sum.inr (parent, response, i) => if parent then V response i else U response i

theorem incrementEntryPolynomial_degree (r : ℕ) [NeZero r] (a b : ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ) (i : Fin r) :
    (incrementEntryPolynomial r a b T y m i).totalDegree ≤ m + r + 1 := by
  have hdet {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial (parentInverseVariables r) ℝ))
      (hM : ∀ u v, (M u v).totalDegree ≤ 1) : M.det.totalDegree ≤ Fintype.card n := by
    rw [Matrix.det_apply]
    refine totalDegree_finsetSum_le fun σ _ => ?_
    rw [Units.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    exact (Finset.sum_le_sum fun u _ => hM (σ u) u).trans (by simp)
  have hadjFn : ∀ (r' : ℕ) (M : Matrix (Fin r') (Fin r') (MvPolynomial (parentInverseVariables r) ℝ)),
      (∀ u v, (M u v).totalDegree ≤ 1) → ∀ k l, (M.adjugate k l).totalDegree ≤ r' - 1 := fun r' => by
    cases r' with
    | zero => intro _ _ k; exact Fin.elim0 k
    | succ q =>
      intro M hM k l
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      refine (totalDegree_mul _ _).trans ?_
      have hz : ((-1 : MvPolynomial (parentInverseVariables r) ℝ) ^ (l.val + k.val)).totalDegree ≤ 0 := by
        simpa using totalDegree_pow (-1 : MvPolynomial (parentInverseVariables r) ℝ) (l.val + k.val)
      simpa using Nat.add_le_add hz (hdet (M.submatrix l.succAbove k.succAbove) fun _ _ => hM _ _)
  have hraw (resp : Bool) (j : Fin r) : (rawNumeratorPolynomial r T resp j).totalDegree ≤ r + 1 := by
    let P : Matrix (Fin r) (Fin r) (MvPolynomial (parentInverseVariables r) ℝ) :=
      Matrix.of fun u v => X (Sum.inr ⟨0, (u, v)⟩)
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · exact Nat.add_le_add ((totalDegree_rename_le _ _).trans (by simpa using hdet P fun _ _ => by simp [P])) (by simp)
    · refine totalDegree_finsetSum_le fun u _ => totalDegree_finsetSum_le fun k _ => totalDegree_finsetSum_le fun l _ => ?_
      have hadj := hadjFn r P (fun _ _ => by simp [P]) k l
      have h1 : (rename (Sum.inl : parentInverseVariables r → incrementVariables r) (X (Sum.inl (j, u))) * C (T u k)).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by simp)
      have h2 : (rename (Sum.inl : parentInverseVariables r → incrementVariables r) (X (Sum.inl (j, u))) * C (T u k) *
          rename Sum.inl (P.adjugate k l)).totalDegree ≤ 1 + (r - 1) :=
        (totalDegree_mul _ _).trans (Nat.add_le_add h1 ((totalDegree_rename_le _ _).trans hadj))
      have h3 : (rename (Sum.inl : parentInverseVariables r → incrementVariables r) (X (Sum.inl (j, u))) * C (T u k) *
          rename Sum.inl (P.adjugate k l) * X (Sum.inr (true, resp, l))).totalDegree ≤ 1 + (r - 1) + 1 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add h2 (by simp))
      exact h3.trans (by have := NeZero.ne r; omega)
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  have hnum : (numeratorPolynomial r T y j).totalDegree ≤ r + 1 :=
    (totalDegree_sub _ _).trans (max_le (hraw false j) ((totalDegree_mul (C y) _).trans (by simpa using hraw true j)))
  exact (Nat.add_le_add ((totalDegree_rename_le _ _).trans (truncationEntryPolynomial_degree r _ a b i j m)) hnum).trans_eq (by omega)

theorem incrementEntryPolynomial_affine (r : ℕ) (a b : ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ) (i : Fin r) :
    incrementEntryPolynomial r a b T y m i =
      rawIncrementEntryPolynomial r a b T false m i - C y * rawIncrementEntryPolynomial r a b T true m i := by
  unfold incrementEntryPolynomial numeratorPolynomial rawIncrementEntryPolynomial
  simp_rw [mul_sub, mul_left_comm _ (C y)]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem incrementEntryPolynomial_error {r : ℕ} [NeZero r]
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (A C T : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hSpecA : spectrum ℝ A ⊆ Set.Icc a b) (hSpecC : spectrum ℝ C ⊆ Set.Icc a b)
    (Q R : (Matrix (Fin r) (Fin r) ℝ)ˣ) (χ : ℝ)
    (hχ : ‖(Q : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ)
    (U V : Bool → Fin r → ℝ) (y ε : ℝ)
    (hδ : ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      ((matrixSimilarity Q A)⁻¹.mulVec (U false - y • U true) -
        T.mulVec ((matrixSimilarity R C)⁻¹.mulVec (V false - y • V true)))‖ ≤ ε)
    (m : ℕ) :
    let G := matrixSimilarity Q A
    let Cminus := matrixSimilarity R C
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      ((fun i => eval (incrementValuation G Cminus U V)
          (incrementEntryPolynomial r a b T y m i)) -
        (G⁻¹.mulVec (U false - y • U true) -
          T.mulVec (Cminus⁻¹.mulVec (V false - y • V true))))‖ ≤
      (χ ^ 2 * b ^ (r + 1) * parentInverseErrorConstant a b r) * ε *
        ((m + 1 : ℕ) : ℝ) ^ r *
        Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  dsimp only
  let G := matrixSimilarity Q A
  let Cminus := matrixSimilarity R C
  let β := U false - y • U true
  let βminus := V false - y • V true
  let N : Fin r → ℝ := Cminus.det • β - G.mulVec (T.mulVec (Cminus.adjugate.mulVec βminus))
  have hdet0 {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian) (hSp : spectrum ℝ M ⊆ Set.Icc a b) : M.det ≠ 0 := by
    rw [hM.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (ha.trans_le (hSp (hM.eigenvalues_mem_spectrum_real i)).1).ne'
  have hG : G.det ≠ 0 := by rw [show G.det = A.det from Matrix.det_units_conj Q A]; exact hdet0 hA hSpecA
  have hCm : Cminus.det ≠ 0 := by rw [show Cminus.det = C.det from Matrix.det_units_conj R C]; exact hdet0 hC hSpecC
  have hχ0 : 0 ≤ χ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ
  have hb : 0 < b := ha.trans hab
  have hM0 : 0 ≤ parentInverseErrorConstant a b r := by
    unfold parentInverseErrorConstant
    exact mul_nonneg (by have := Real.sqrt_pos.mpr (mul_pos ha hb); positivity)
      (tsum_nonneg fun k => mul_nonneg (by positivity) (pow_nonneg (intervalRho_pos a b ha hab).le _))
  have hid : Cminus.det⁻¹ • G⁻¹.mulVec N = G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus) := by
    have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
    rw [show N = Cminus.det • β - G.mulVec (T.mulVec (Cminus.adjugate.mulVec βminus)) from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hu,
      Matrix.one_mulVec, smul_sub, smul_smul, inv_mul_cancel₀ hCm, one_smul]
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have heval (i : Fin r) : eval (incrementValuation G Cminus U V) (incrementEntryPolynomial r a b T y m i) =
      (truncationMatrix a b G (fun _ : Fin 1 => Cminus) m).mulVec N i := by
    have hraw (resp : Bool) (j : Fin r) : eval (incrementValuation G Cminus U V) (rawNumeratorPolynomial r T resp j) =
        (Cminus.det • U resp - G.mulVec (T.mulVec (Cminus.adjugate.mulVec (V resp)))) j := by
      let f := eval₂Hom (RingHom.id ℝ) (entryValuation G (fun _ : Fin 1 => Cminus))
      have hm : f.mapMatrix (Matrix.of fun u v : Fin r => (X (Sum.inr ⟨0, (u, v)⟩) : MvPolynomial (parentInverseVariables r) ℝ)) = Cminus := by
        ext u v; simp [f, entryValuation, RingHom.mapMatrix_apply]
      have hd : eval (incrementValuation G Cminus U V)
          (rename Sum.inl (Matrix.of fun u v : Fin r => (X (Sum.inr ⟨0, (u, v)⟩) : MvPolynomial (parentInverseVariables r) ℝ)).det) = Cminus.det := by
        rw [eval_rename]; change f _ = Cminus.det; rw [f.map_det, hm]
      have ha' (k l : Fin r) : eval (incrementValuation G Cminus U V)
          (rename Sum.inl ((Matrix.of fun u v : Fin r => (X (Sum.inr ⟨0, (u, v)⟩) : MvPolynomial (parentInverseVariables r) ℝ)).adjugate k l)) =
          Cminus.adjugate k l := by
        rw [eval_rename]; change f _ = Cminus.adjugate k l
        have h := congrArg (fun M => M k l) (f.map_adjugate (Matrix.of fun u v : Fin r => (X (Sum.inr ⟨0, (u, v)⟩) : MvPolynomial (parentInverseVariables r) ℝ)))
        rwa [hm] at h
      simp only [rawNumeratorPolynomial, eval_sub, eval_mul, eval_sum, eval_C, eval_X, incrementValuation,
        Bool.false_eq_true, ↓reduceIte, rename_X, entryValuation, hd, ha']
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp only [incrementEntryPolynomial, numeratorPolynomial, eval_sum, eval_mul, eval_sub, eval_C, hraw]
    simp_rw [eval_rename]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    simp only [N, β, βminus, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsim : truncationMatrix a b G (fun _ : Fin 1 => Cminus) m =
      matrixSimilarity Q (truncationMatrix a b A (fun _ : Fin 1 => C) m) := by
    have hkc (M : Matrix (Fin r) (Fin r) ℝ) (l : ℕ) :
        coefficientMatrix l (kernelSeries a b M) = Polynomial.aeval M (kernelCoefficientPolynomial a b l) := by
      ext _ _; simp only [coefficientMatrix, kernelSeries, PowerSeries.coeff_mk]
    have hk (U : (Matrix (Fin r) (Fin r) ℝ)ˣ) (M : Matrix (Fin r) (Fin r) ℝ) :
        kernelSeries a b (matrixSimilarity U M) =
          PowerSeries.C.mapMatrix (U : Matrix (Fin r) (Fin r) ℝ) * kernelSeries a b M *
            PowerSeries.C.mapMatrix (↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ) := by
      ext u v k
      change (coefficientMatrix k (kernelSeries a b (matrixSimilarity U M))) u v = (coefficientMatrix k (_ * _ * _)) u v
      rw [coefficientMatrix_mul_constant, coefficientMatrix_constant_mul, hkc, hkc]
      exact congrArg (fun M => M u v) (Polynomial.aeval_algHom_apply (matrixSimilarity U) M _)
    have hcomb : combinedSeries a b G (fun _ : Fin 1 => Cminus) =
        PowerSeries.map (matrixSimilarity Q).toRingHom (combinedSeries a b A (fun _ : Fin 1 => C)) := by
      rw [combinedSeries, combinedSeries, map_mul]
      have hms : matrixSeries (kernelSeries a b G) = PowerSeries.map (matrixSimilarity Q).toRingHom (matrixSeries (kernelSeries a b A)) :=
        PowerSeries.ext fun k => by
          rw [matrixSeries_coefficient, PowerSeries.coeff_map, matrixSeries_coefficient, hkc, hkc]
          exact Polynomial.aeval_algHom_apply (matrixSimilarity Q) A _
      have hdetC : (kernelSeries a b Cminus).det = (kernelSeries a b C).det := by
        rw [hk R C]
        simpa using Matrix.det_units_conj
          (Units.map (PowerSeries.C.mapMatrix : Matrix (Fin r) (Fin r) ℝ →+* Matrix (Fin r) (Fin r) (PowerSeries ℝ)).toMonoidHom R)
          (kernelSeries a b C)
      rw [hms]; simp only [Fin.prod_univ_one, hdetC]
      congr 1; exact PowerSeries.ext fun k => by
        simp only [PowerSeries.coeff_map]
        exact ((matrixSimilarity Q).commutes _).symm
    rw [truncationMatrix_eq_scaled_sum, truncationMatrix_eq_scaled_sum]
    simp_rw [hcomb, PowerSeries.coeff_map]; rw [map_smul, map_sum]; rfl
  have herr : ‖Cminus.det⁻¹ • G⁻¹ - truncationMatrix a b G (fun _ : Fin 1 => Cminus) m‖ ≤
      χ * parentInverseErrorConstant a b r * ((m + 1 : ℕ) : ℝ) ^ r * Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
    have hGinv : G⁻¹ = matrixSimilarity Q A⁻¹ := by
      change ((Q : Matrix (Fin r) (Fin r) ℝ) * A * (↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ))⁻¹ =
        (Q : Matrix (Fin r) (Fin r) ℝ) * A⁻¹ * (↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ)
      simp only [Matrix.mul_inv_rev, ← Matrix.coe_units_inv, inv_inv, Matrix.mul_assoc]
    rw [show Cminus.det = C.det from Matrix.det_units_conj R C, hGinv, hsim, ← map_smul, ← map_sub]
    have hbase := matrix_determinant_truncation_error (N := 1) (dims := fun _ : Fin 1 => r)
      a b ha hab A hA hSpecA (fun _ : Fin 1 => C) (fun _ => hC) (fun _ => hSpecC) m
    simp only [Fin.sum_univ_one, Fin.prod_univ_one] at hbase
    have hpow : intervalRho a b ^ m = Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
      rw [show intervalRho a b = Real.exp (-exteriorTau ((a + b) / (b - a))) from (exp_neg_exteriorTau a b ha hab).symm,
        ← Real.exp_nat_mul]; congr 1; ring
    refine (matrixSimilarity_norm_le Q _).trans ((mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans ?_)
    refine (mul_le_mul_of_nonneg_left hbase hχ0).trans_eq ?_
    rw [hpow]; unfold parentInverseErrorConstant; ring
  have hNle : ‖(EuclideanSpace.equiv (Fin r) ℝ).symm N‖ ≤ χ * b ^ (r + 1) * ε := by
    have hfac : N = Cminus.det • G.mulVec (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)) := by
      have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
      simpa only [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hCm, one_smul,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hu, Matrix.one_mulVec] using
        congrArg (fun v : Fin r → ℝ => Cminus.det • G.mulVec v) hid
    have hnormA : ‖A‖ ≤ b := by
      rw [← cfc_id ℝ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
      exact norm_cfc_le hb.le fun x hx => by simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (ha.le.trans (hSpecA hx).1)] using (hSpecA hx).2
    have hnormG : ‖G‖ ≤ χ * b :=
      (matrixSimilarity_norm_le Q A).trans ((mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hnormA hχ0))
    have hdetC : |Cminus.det| ≤ b ^ r := by
      rw [show Cminus.det = C.det from Matrix.det_units_conj R C, hC.det_eq_prod_eigenvalues, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (g := fun _ => b) (fun _ _ => abs_nonneg _) fun i _ => by
        have h := hSpecC (hC.eigenvalues_mem_spectrum_real i)
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        rw [abs_of_nonneg (ha.le.trans h.1)]; exact h.2).trans_eq (by simp)
    rw [hfac]
    change ‖Cminus.det • (EuclideanSpace.equiv (Fin r) ℝ).symm (G.mulVec _)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc |Cminus.det| * ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (G.mulVec _)‖
        ≤ b ^ r * (‖G‖ * ‖(EuclideanSpace.equiv (Fin r) ℝ).symm _‖) :=
          mul_le_mul hdetC (G.l2_opNorm_mulVec _) (norm_nonneg _) (by positivity)
      _ ≤ b ^ r * ((χ * b) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hnormG hδ (norm_nonneg _) (by positivity)) (by positivity)
      _ = χ * b ^ (r + 1) * ε := by rw [pow_succ]; ring
  change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
    ((fun i => eval (incrementValuation G Cminus U V) (incrementEntryPolynomial r a b T y m i)) - _)‖ ≤ _
  simp_rw [heval]
  rw [show (fun i => (truncationMatrix a b G (fun _ : Fin 1 => Cminus) m).mulVec N i) =
    (truncationMatrix a b G (fun _ : Fin 1 => Cminus) m).mulVec N from rfl,
    ← hid, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
  refine ((truncationMatrix a b G (fun _ : Fin 1 => Cminus) m - Cminus.det⁻¹ • G⁻¹).l2_opNorm_mulVec _).trans ?_
  rw [norm_sub_rev]
  exact (mul_le_mul herr hNle (norm_nonneg _) (by positivity)).trans_eq (by ring)

def perturbationConstant (η : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * η ^ k

private lemma perturbationConstant_pos (η : ℝ) (hη : 0 < η) (hη1 : η < 1) : 0 < perturbationConstant η :=
  (by simpa using RoughRegime.SeriesBounds.weighted_geometric_summable 1 η hη hη1 :
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * η ^ k).tsum_pos (fun _ => by positivity) 0 (by simp)

def normalizeMatrix {n : Type*} [Fintype n] [DecidableEq n] (lo hi : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (intervalHalfWidth lo hi)⁻¹ • (A - intervalCenter lo hi • 1)

theorem matrix_entry_norm_le_l2 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hi := PiLp.norm_apply_le (T e) i
  have hentry : (T e) i = A i j := by simp [T, e, Matrix.toEuclideanCLM_toLp, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  rw [hentry] at hi
  exact hi.trans (by simpa [e, T, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm e)

private def ofRealMatrixStarAlgHom {n : Type*} [Fintype n] [DecidableEq n] : Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' := fun a => by ext i j; change ((if i = j then a else 0 : ℝ) : ℂ) = if i = j then (a : ℂ) else 0; split_ifs <;> simp
    map_star' := fun _ => by ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }

private lemma complexify_matrix_spectrum {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) : spectrum ℝ (A.map Complex.ofReal) = spectrum ℝ A :=
  (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).map_spectrum_real ofRealMatrixStarAlgHom
    (fun _ _ h => Matrix.ext fun i j => Complex.ofReal_injective (congrArg (fun M : Matrix n n ℂ => M i j) h))
    ofRealMatrixStarAlgHom.toAlgHom.toLinearMap.continuous_of_finiteDimensional

theorem complexify_matrix_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  let φ := ofRealMatrixStarAlgHom (n := n)
  change ‖φ A‖ = ‖A‖
  have hs : IsSelfAdjoint (star A * A) := .star_mul_self A
  have hgR := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (star A * A) hs
  have hgC := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (φ (star A * A)) (hs.map φ)
  have hspec : spectrum ℝ (φ (star A * A)) = spectrum ℝ (star A * A) :=
    complexify_matrix_spectrum (star A * A) (Matrix.isHermitian_iff_isSelfAdjoint.mpr hs)
  rw [hspec] at hgC
  have he : ‖φ (star A * A)‖ = ‖star A * A‖ := hgC.unique hgR
  rw [show φ (star A * A) = star (φ A) * φ A by rw [map_mul, map_star],
    CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at he
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he

def polynomialCoordinateBound {V : Type*} [Fintype V] [DecidableEq V] (P : MvPolynomial V ℝ) (R : ℝ) : ℝ :=
  ∑ α ∈ P.support, ‖P.coeff α‖ * ∏ j : V, R ^ α j

def currentCoordinateCLM (r : ℕ) : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  ({ toFun := fun z i j => z (Sum.inl (Sum.inl (i, j))), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
    (incrementVariables r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ).toContinuousLinearMap

def parentCoordinateCLM (r : ℕ) : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  ({ toFun := fun z i j => z (Sum.inl (Sum.inr ⟨0, (i, j)⟩)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
    (incrementVariables r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ).toContinuousLinearMap

def incrementFinPolynomial (r : ℕ) (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (y : ℝ) (m : ℕ) (i : Fin r) : MvPolynomial (Fin (Fintype.card (incrementVariables r))) ℝ :=
  rename (Fintype.equivFin (incrementVariables r)) (incrementEntryPolynomial r lo hi T y m i)

def currentRealCoordinateMatrix (r : ℕ) (u : incrementVariables r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => u (Sum.inl (Sum.inl (i, j)))

def parentRealCoordinateMatrix (r : ℕ) (u : incrementVariables r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => u (Sum.inl (Sum.inr ⟨0, (i, j)⟩))

def similarInverseCoordinateRadius (r : ℕ) (lo hi η χ : ℝ) : ℝ :=
  min 1 ((4 * perturbationConstant η)⁻¹ /
    (χ * max 1 (|(intervalHalfWidth lo hi)⁻¹| * (‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖))))

private lemma similarInverseCoordinateRadius_pos (r : ℕ) (lo hi η χ : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hχ : 0 < χ) : 0 < similarInverseCoordinateRadius r lo hi η χ := by
  have := perturbationConstant_pos η hη hη1
  exact lt_min zero_lt_one (div_pos (by positivity) (mul_pos hχ (zero_lt_one.trans_le (le_max_left _ _))))

def similarIncrementEnvelope (r : ℕ) (lo hi q χ L Y : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (|(intervalGeometricMean lo hi ^ (r + 1))⁻¹| *
    ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (4 * χ) ^ (r + 1)) *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (r + 1) * q ^ k) *
  ∑ j : Fin r, (polynomialCoordinateBound (rawNumeratorPolynomial r T false j) (L + 1) +
    Y * polynomialCoordinateBound (rawNumeratorPolynomial r T true j) (L + 1))

structure InverseDerivativeCenter (r : ℕ) [NeZero r] (lo hi χ L : ℝ) where
  moments : incrementVariables r → ℝ
  normBound : ‖moments‖ ≤ L
  currentChart : (Matrix (Fin r) (Fin r) ℝ)ˣ
  parentChart : (Matrix (Fin r) (Fin r) ℝ)ˣ
  currentCondition : ‖(currentChart : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑currentChart⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ
  parentCondition : ‖(parentChart : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑parentChart⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ
  currentHermitian : (matrixSimilarity currentChart⁻¹ (currentRealCoordinateMatrix r moments)).IsHermitian
  parentHermitian : (matrixSimilarity parentChart⁻¹ (parentRealCoordinateMatrix r moments)).IsHermitian
  currentSpectrum : spectrum ℝ (matrixSimilarity currentChart⁻¹ (currentRealCoordinateMatrix r moments)) ⊆ Set.Icc lo hi
  parentSpectrum : spectrum ℝ (matrixSimilarity parentChart⁻¹ (parentRealCoordinateMatrix r moments)) ⊆ Set.Icc lo hi

def inverseDerivativeRate (r : ℕ) (lo hi η χ : ℝ) : ℝ :=
  Real.exp 1 / similarInverseCoordinateRadius r lo hi η χ

theorem inverseDerivativeRate_pos (r : ℕ) [NeZero r] (lo hi η χ : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hχ : 0 < χ) : 0 < inverseDerivativeRate r lo hi η χ :=
  div_pos (Real.exp_pos _) (similarInverseCoordinateRadius_pos r lo hi η χ hη hη1 hχ)

def incrementFinVector (r : ℕ) (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ) :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → Fin r → ℝ :=
  fun x i => eval x (incrementFinPolynomial r lo hi T y m i)

theorem incrementFinVector_contDiff (r : ℕ) (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (incrementFinVector r lo hi T y m) :=
  contDiff_pi.mpr fun _ => RoughRegime.PolynomialDerivatives.polynomial_contDiff _

private lemma chebyshev_perturbation_bound {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]
    (x y : R) (hx : ∀ n : ℕ, ‖Polynomial.aeval x (Polynomial.Chebyshev.T ℝ (n : ℤ))‖ ≤ 1)
    (η δ : ℝ) (hη : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ * perturbationConstant η ≤ 1) (hd : ‖y - x‖ ≤ δ) (n : ℕ) :
    η ^ n * ‖Polynomial.aeval y (Polynomial.Chebyshev.T ℝ (n : ℤ))‖ ≤ 2 := by
  let T (z : R) (k : ℕ) := Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (k : ℤ))
  let U (k : ℤ) := Polynomial.aeval x (Polynomial.Chebyshev.U ℝ k)
  let F (j : ℕ) := if j = 0 then y - x else 2 * (y - x) * T y j
  have h2 : ‖(2 : R)‖ = 2 := by
    rw [show (2 : R) = (2 : ℝ) • (1 : R) by norm_num [Algebra.smul_def, map_ofNat], norm_smul, norm_one, Real.norm_two, mul_one]
  have hTrec (z : R) (k : ℕ) : T z (k + 2) = 2 * z * T z (k + 1) - T z k := by
    simp only [T, show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, Polynomial.Chebyshev.T_add_two, map_sub, map_mul, map_ofNat, Polynomial.aeval_X]; push_cast; rfl
  have hUrec (k : ℤ) : U (k + 1) = 2 * x * U k - U (k - 1) := by
    simp only [U, Polynomial.Chebyshev.U_add_one, map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
  have hid (k : ℕ) : T y k - T x k = ∑ j ∈ Finset.range k, U ((k : ℤ) - 1 - j) * F j := by
    induction k using Nat.twoStepInduction with
    | zero => simp [T]
    | one => simp [T, U, F]
    | more k hk hk1 =>
      rw [hTrec y, hTrec x]
      have hresp : ∑ j ∈ Finset.range (k + 2), U (((k + 2 : ℕ) : ℤ) - 1 - j) * F j =
          2 * x * (∑ j ∈ Finset.range (k + 1), U (((k + 1 : ℕ) : ℤ) - 1 - j) * F j) -
          (∑ j ∈ Finset.range k, U ((k : ℤ) - 1 - j) * F j) + F (k + 1) := by
        push_cast; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; push_cast
        simp only [show (k : ℤ) + 2 - 1 - k = 1 by ring, show (k : ℤ) + 2 - 1 - (k + 1) = 0 by ring,
          show (k : ℤ) + 1 - 1 - k = 0 by ring, U, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, map_one, map_mul, map_ofNat, Polynomial.aeval_X, one_mul]
        have hi1 (j : ℕ) : (k : ℤ) + 2 - 1 - j = ((k : ℤ) + 1 - 1 - j) + 1 := by ring
        have hi2 (j : ℕ) : (k : ℤ) + 1 - 1 - j - 1 = (k : ℤ) - 1 - j := by ring
        change (∑ j ∈ Finset.range k, U ((k : ℤ) + 2 - 1 - j) * F j) + 2 * x * F k + F (k + 1) =
          2 * x * ((∑ j ∈ Finset.range k, U ((k : ℤ) + 1 - 1 - j) * F j) + F k) -
          (∑ j ∈ Finset.range k, U ((k : ℤ) - 1 - j) * F j) + F (k + 1)
        simp_rw [hi1, hUrec, hi2]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; noncomm_ring
      rw [hresp, ← hk, ← hk1]
      simp only [F, show k + 1 ≠ 0 by omega, ↓reduceIte]; noncomm_ring
  have hUnorm (k : ℕ) : ‖U (k : ℤ)‖ ≤ (k : ℝ) + 1 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [U]
    | one =>
      have hx1 : ‖x‖ ≤ 1 := by simpa [T] using hx 1
      simp only [U, Nat.cast_one, Polynomial.Chebyshev.U_one, map_mul, map_ofNat, Polynomial.aeval_X]
      exact (norm_mul_le _ _).trans (by rw [h2]; linarith)
    | more k hk _ =>
      have he : U ((k + 2 : ℕ) : ℤ) = 2 * T x (k + 2) + U (k : ℤ) := by
        simp only [U, T, show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, Polynomial.Chebyshev.U_eq_two_mul_T_add_U, map_add, map_mul, map_ofNat]
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans_eq (by rw [h2])) hk).trans (by push_cast; linarith [show ‖T x (k + 2)‖ ≤ 1 from hx (k + 2)]))
  have hvol (k : ℕ) : ‖T y k‖ ≤ 1 + 2 * δ * ∑ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) * ‖T y j‖ := by
    rw [sub_eq_iff_eq_add'.mp (hid k)]
    refine (norm_add_le _ _).trans (add_le_add (hx k) ((norm_sum_le _ _).trans ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk := Finset.mem_range.mp hj
    have hF : ‖F j‖ ≤ 2 * δ * ‖T y j‖ := by
      dsimp only [F]; split_ifs with h0
      · subst h0; simpa [T] using hd.trans (by linarith)
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (by rw [h2]; gcongr)) (norm_nonneg _))
    rw [show (k : ℤ) - 1 - j = ((k - 1 - j : ℕ) : ℤ) by omega]
    have hcast : ((k - 1 - j : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by exact_mod_cast show k - 1 - j + 1 = k - j by omega
    calc ‖U ((k - 1 - j : ℕ) : ℤ) * F j‖ ≤ ‖U ((k - 1 - j : ℕ) : ℤ)‖ * ‖F j‖ := norm_mul_le _ _
      _ ≤ (((k - 1 - j : ℕ) : ℝ) + 1) * (2 * δ * ‖T y j‖) := mul_le_mul (hUnorm _) hF (norm_nonneg _) (by positivity)
      _ = 2 * δ * (((k - j : ℕ) : ℝ) * ‖T y j‖) := by rw [hcast]; ring
  have hconv (k : ℕ) : (∑ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) * η ^ (k - j)) ≤ perturbationConstant η := by
    have hs : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * η ^ j := by
      simpa using RoughRegime.SeriesBounds.weighted_geometric_summable 1 η hη hη1
    rw [← Finset.sum_range_reflect]
    calc ∑ j ∈ Finset.range k, ((k - (k - 1 - j) : ℕ) : ℝ) * η ^ (k - (k - 1 - j))
        = ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * η ^ (j + 1) :=
          Finset.sum_congr rfl fun j hj => by rw [show k - (k - 1 - j) = j + 1 by have := Finset.mem_range.mp hj; omega]
      _ ≤ ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) * η ^ j :=
          Finset.sum_le_sum fun j _ => by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * η ^ j by positivity]
      _ ≤ perturbationConstant η := hs.sum_le_tsum (Finset.range k) fun _ _ => by positivity
  induction n using Nat.strong_induction_on with
  | h k ih =>
    have hsum : ∑ j ∈ Finset.range k, η ^ k * (((k - j : ℕ) : ℝ) * ‖T y j‖) ≤
        ∑ j ∈ Finset.range k, 2 * (((k - j : ℕ) : ℝ) * η ^ (k - j)) := Finset.sum_le_sum fun j hj => by
      have hjk := Finset.mem_range.mp hj
      have hp : η ^ k = η ^ (k - j) * η ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk.le]
      rw [hp]; nlinarith [ih j hjk, show (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) * η ^ (k - j) by positivity]
    calc η ^ k * ‖T y k‖ ≤ η ^ k * (1 + 2 * δ * ∑ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) * ‖T y j‖) :=
          mul_le_mul_of_nonneg_left (hvol k) (pow_nonneg hη.le k)
      _ = η ^ k + 2 * δ * ∑ j ∈ Finset.range k, η ^ k * (((k - j : ℕ) : ℝ) * ‖T y j‖) := by rw [← Finset.mul_sum]; ring
      _ ≤ 1 + 2 * δ * ∑ j ∈ Finset.range k, 2 * (((k - j : ℕ) : ℝ) * η ^ (k - j)) :=
          add_le_add (pow_le_one₀ hη.le hη1.le) (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = 1 + 4 * δ * ∑ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) * η ^ (k - j) := by rw [← Finset.mul_sum]; ring
      _ ≤ 1 + 4 * δ * perturbationConstant η := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hconv k) (by positivity))
      _ ≤ 2 := by linarith

theorem paper_inverse_vector_derivative_bound (r : ℕ) [NeZero r]
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi)
    (η : ℝ) (hρη : intervalRho lo hi < η) (hη1 : η < 1)
    (χ : ℝ) (hχ : 0 < χ) (L Y : ℝ) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (hy : |y| ≤ Y)
    (c : InverseDerivativeCenter r lo hi χ L) (m k : ℕ)
    (v : Fin k → Fin (Fintype.card (incrementVariables r)) → ℝ) :
    ‖iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m)
      (fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j)) v‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T * (k.factorial : ℝ) *
        inverseDerivativeRate r lo hi η χ ^ k * ∏ j, ‖v j‖ := by
  have hρ := intervalRho_pos lo hi hlo hlt
  have hη : 0 < η := hρ.trans hρη
  have hq : 0 < intervalRho lo hi / η := div_pos hρ hη
  have hq1 : intervalRho lo hi / η < 1 := (div_lt_one hη).mpr hρη
  have hKpos := perturbationConstant_pos η hη hη1
  have hRad := similarInverseCoordinateRadius_pos r lo hi η χ hη hη1 hχ
  have hRate : 0 < inverseDerivativeRate r lo hi η χ := div_pos (Real.exp_pos _) hRad
  have hEnv0 : 0 ≤ similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T := by
    unfold similarIncrementEnvelope polynomialCoordinateBound
    exact mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
      (Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg hY (Finset.sum_nonneg fun _ _ => by positivity)))
  let cpxU (U : (Matrix (Fin r) (Fin r) ℝ)ˣ) : (Matrix (Fin r) (Fin r) ℂ)ˣ :=
    Units.map Complex.ofRealHom.mapMatrix.toMonoidHom U
  have hcpxCond (U : (Matrix (Fin r) (Fin r) ℝ)ˣ) :
      ‖(cpxU U : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑(cpxU U)⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ =
      ‖(U : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ := by
    change ‖(U : Matrix (Fin r) (Fin r) ℝ).map Complex.ofReal‖ * ‖(↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ).map Complex.ofReal‖ = _
    rw [complexify_matrix_norm, complexify_matrix_norm]
  have hcpxSim (U : (Matrix (Fin r) (Fin r) ℝ)ˣ) (A : Matrix (Fin r) (Fin r) ℝ) :
      matrixSimilarity (cpxU U)⁻¹ (A.map Complex.ofReal) = (matrixSimilarity U⁻¹ A).map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix (↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ) * Complex.ofRealHom.mapMatrix A *
      Complex.ofRealHom.mapMatrix (U : Matrix (Fin r) (Fin r) ℝ) =
      Complex.ofRealHom.mapMatrix ((↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ) * A * (U : Matrix (Fin r) (Fin r) ℝ))
    rw [map_mul, map_mul]
  let Q := cpxU c.currentChart
  let S := cpxU c.parentChart
  let z₀ : incrementVariables r → ℂ := fun j => (c.moments j : ℂ)
  have hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ := (hcpxCond _).trans_le c.currentCondition
  have hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ := (hcpxCond _).trans_le c.parentCondition
  have hAeq : matrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀) =
      (matrixSimilarity c.currentChart⁻¹ (currentRealCoordinateMatrix r c.moments)).map Complex.ofReal := by
    change matrixSimilarity (cpxU c.currentChart)⁻¹ ((currentRealCoordinateMatrix r c.moments).map Complex.ofReal) = _
    exact hcpxSim _ _
  have hCeq : matrixSimilarity S⁻¹ (parentCoordinateCLM r z₀) =
      (matrixSimilarity c.parentChart⁻¹ (parentRealCoordinateMatrix r c.moments)).map Complex.ofReal := by
    change matrixSimilarity (cpxU c.parentChart)⁻¹ ((parentRealCoordinateMatrix r c.moments).map Complex.ofReal) = _
    exact hcpxSim _ _
  have hA : (matrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀)).IsHermitian := by
    rw [hAeq]; exact c.currentHermitian.map _ fun _ => by simp
  have hC : (matrixSimilarity S⁻¹ (parentCoordinateCLM r z₀)).IsHermitian := by
    rw [hCeq]; exact c.parentHermitian.map _ fun _ => by simp
  have hASpec : spectrum ℝ (matrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀)) ⊆ Set.Icc lo hi := by
    rw [hAeq, complexify_matrix_spectrum _ c.currentHermitian]; exact c.currentSpectrum
  have hCSpec : spectrum ℝ (matrixSimilarity S⁻¹ (parentCoordinateCLM r z₀)) ⊆ Set.Icc lo hi := by
    rw [hCeq, complexify_matrix_spectrum _ c.parentHermitian]; exact c.parentSpectrum
  have hnbhd (z : incrementVariables r → ℂ) (hz : ‖z - z₀‖ < similarInverseCoordinateRadius r lo hi η χ) (i : Fin r) :
      ‖eval₂ Complex.ofRealHom z (incrementEntryPolynomial r lo hi T y m i)‖ ≤
        similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T := by
    let δ := (4 * perturbationConstant η)⁻¹
    have hsmall : 4 * δ * perturbationConstant η ≤ 1 := by dsimp [δ]; field_simp [hKpos.ne']; norm_num
    have hkern (F : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ)
        (hF : ‖F‖ ≤ ‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖)
        (U : (Matrix (Fin r) (Fin r) ℂ)ˣ) (hU : ‖(U : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑U⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
        (hH : (matrixSimilarity U⁻¹ (F z₀)).IsHermitian) (hSp : spectrum ℝ (matrixSimilarity U⁻¹ (F z₀)) ⊆ Set.Icc lo hi)
        (a b : Fin r) (j : ℕ) :
        ‖(Polynomial.aeval (F z) (kernelCoefficientPolynomial lo hi j)) a b‖ ≤ (4 * χ) * (intervalRho lo hi / η) ^ j := by
      let D := max 1 (|(intervalHalfWidth lo hi)⁻¹| * (‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖))
      have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
      have hpert : χ * ‖normalizeMatrix lo hi (F z) - normalizeMatrix lo hi (F z₀)‖ ≤ δ := by
        rw [show normalizeMatrix lo hi (F z) - normalizeMatrix lo hi (F z₀) =
          (intervalHalfWidth lo hi)⁻¹ • F (z - z₀) by simp only [normalizeMatrix, ← smul_sub, map_sub]; congr 1; abel,
          norm_smul, Real.norm_eq_abs]
        have hc : |(intervalHalfWidth lo hi)⁻¹| * ‖F‖ ≤ D := (mul_le_mul_of_nonneg_left hF (abs_nonneg _)).trans (le_max_right _ _)
        calc χ * (|(intervalHalfWidth lo hi)⁻¹| * ‖F (z - z₀)‖)
            ≤ χ * (|(intervalHalfWidth lo hi)⁻¹| * (‖F‖ * ‖z - z₀‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.le_opNorm _) (abs_nonneg _)) hχ.le
          _ ≤ (χ * D) * ‖z - z₀‖ := by nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hχ.le (norm_nonneg (z - z₀)))]
          _ ≤ δ := by simpa only [mul_comm (χ * D)] using (le_div_iff₀ (mul_pos hχ hD)).mp (hz.le.trans (min_le_right _ _))
      have hnormSim (M : Matrix (Fin r) (Fin r) ℂ) :
          normalizeMatrix lo hi (matrixSimilarity U⁻¹ M) = matrixSimilarity U⁻¹ (normalizeMatrix lo hi M) := by
        simp [normalizeMatrix, map_sub, map_smul]
      have hd' : ‖normalizeMatrix lo hi (matrixSimilarity U⁻¹ (F z)) -
          normalizeMatrix lo hi (matrixSimilarity U⁻¹ (F z₀))‖ ≤ δ := by
        rw [hnormSim, hnormSim, ← map_sub]
        exact (matrixSimilarity_norm_le U⁻¹ _).trans ((mul_le_mul_of_nonneg_right (by simpa [inv_inv, mul_comm] using hU) (norm_nonneg _)).trans hpert)
      have hcenter (j' : ℕ) : ‖Polynomial.aeval (normalizeMatrix lo hi (matrixSimilarity U⁻¹ (F z₀))) (Polynomial.Chebyshev.T ℝ (j' : ℤ))‖ ≤ 1 := by
        have hcomp : Polynomial.aeval (matrixSimilarity U⁻¹ (F z₀)) (normalizedChebyshev lo hi j') =
            Polynomial.aeval (normalizeMatrix lo hi (matrixSimilarity U⁻¹ (F z₀))) (Polynomial.Chebyshev.T ℝ (j' : ℤ)) := by
          rw [normalizedChebyshev, Polynomial.aeval_comp]; congr 1; simp [normalizeMatrix, Algebra.smul_def]
        rw [← hcomp, ← cfc_polynomial _ _ (Matrix.isHermitian_iff_isSelfAdjoint.mp hH)]
        exact norm_cfc_le zero_le_one fun x hx => by
          rw [normalizedChebyshev_eval, Real.norm_eq_abs]
          exact chebyshev_abs_le_one _ (interval_argument_mem lo hi x hlo hlt (hSp hx)) j'
      have hcb := chebyshev_perturbation_bound _ _ hcenter η δ hη hη1 (by positivity) hsmall hd' j
      have hkb : ‖Polynomial.aeval (matrixSimilarity U⁻¹ (F z)) (kernelCoefficientPolynomial lo hi j)‖ ≤ 4 * (intervalRho lo hi / η) ^ j := by
        unfold kernelCoefficientPolynomial
        rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, norm_smul,
          show Polynomial.aeval (matrixSimilarity U⁻¹ (F z)) (normalizedChebyshev lo hi j) =
            Polynomial.aeval (normalizeMatrix lo hi (matrixSimilarity U⁻¹ (F z))) (Polynomial.Chebyshev.T ℝ (j : ℤ)) by
            rw [normalizedChebyshev, Polynomial.aeval_comp]; congr 1; simp [normalizeMatrix, Algebra.smul_def]]
        split_ifs with hj0
        · subst hj0; simp
        · rw [Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_pow, abs_neg, abs_of_pos hρ,
            div_pow, ← mul_div_assoc]
          exact (le_div_iff₀ (pow_pos hη j)).mpr (by nlinarith [pow_pos hρ j])
      have he : Polynomial.aeval (F z) (kernelCoefficientPolynomial lo hi j) =
          matrixSimilarity U (Polynomial.aeval (matrixSimilarity U⁻¹ (F z)) (kernelCoefficientPolynomial lo hi j)) := by
        rw [← Polynomial.aeval_algHom_apply, show matrixSimilarity U (matrixSimilarity U⁻¹ (F z)) = F z by simp [matrixSimilarity, Matrix.mul_assoc]]
      refine (matrix_entry_norm_le_l2 _ a b).trans ?_
      rw [he]
      exact (matrixSimilarity_norm_le U _).trans ((mul_le_mul hU hkb (norm_nonneg _) hχ.le).trans_eq (by ring))
    let cKS (M : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) (PowerSeries ℂ) :=
      fun a b => PowerSeries.mk fun j => (Polynomial.aeval M (kernelCoefficientPolynomial lo hi j)) a b
    have hK : ∀ a b j, ‖PowerSeries.coeff j (cKS (currentCoordinateCLM r z) a b)‖ ≤ (4 * χ) * (intervalRho lo hi / η) ^ j :=
      fun a b j => by simpa only [cKS, PowerSeries.coeff_mk] using hkern (currentCoordinateCLM r) (le_add_of_nonneg_right (norm_nonneg _)) Q hQ hA hASpec a b j
    have hD : ∀ a b j, ‖PowerSeries.coeff j (cKS (parentCoordinateCLM r z) a b)‖ ≤ (4 * χ) * (intervalRho lo hi / η) ^ j :=
      fun a b j => by simpa only [cKS, PowerSeries.coeff_mk] using hkern (parentCoordinateCLM r) (le_add_of_nonneg_left (norm_nonneg _)) S hS hC hCSpec a b j
    have hprod (s : Finset (Fin r)) (f : Fin r → PowerSeries ℂ)
        (hf : ∀ u ∈ s, ∀ j, ‖PowerSeries.coeff j (f u)‖ ≤ (4 * χ) * (intervalRho lo hi / η) ^ j) (j : ℕ) :
        ‖PowerSeries.coeff j (∏ u ∈ s, f u)‖ ≤ (4 * χ) ^ s.card * ((j + 1 : ℕ) : ℝ) ^ s.card * (intervalRho lo hi / η) ^ j := by
      induction s using Finset.induction_on generalizing j with
      | empty =>
        simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, PowerSeries.coeff_one]
        split_ifs with h0
        · subst h0; simp
        · simp only [norm_zero]; positivity
      | @insert u s hu ih =>
        rw [Finset.prod_insert hu, mul_comm, PowerSeries.coeff_mul]
        simpa only [RoughRegime.SeriesBounds.convolution, Finset.card_insert_of_notMem hu, pow_succ] using
          RoughRegime.SeriesBounds.convolution_coefficient_bound (fun l => PowerSeries.coeff l (∏ w ∈ s, f w))
            (fun l => PowerSeries.coeff l (f u)) s.card j (intervalRho lo hi / η) ((4 * χ) ^ s.card) (4 * χ) hq (by positivity) (by positivity)
            (fun l => ih (fun w hw => hf w (Finset.mem_insert_of_mem hw)) l) (hf u (Finset.mem_insert_self ..))
    have hdetBound (j : ℕ) : ‖PowerSeries.coeff j (cKS (parentCoordinateCLM r z)).det‖ ≤
        (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (4 * χ) ^ r * ((j + 1 : ℕ) : ℝ) ^ r * (intervalRho lo hi / η) ^ j := by
      rw [Matrix.det_apply, map_sum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (4 * χ) ^ r * ((j + 1 : ℕ) : ℝ) ^ r * (intervalRho lo hi / η) ^ j) fun σ _ => ?_).trans_eq (by simp [mul_assoc]))
      have hsg : ‖PowerSeries.coeff j (Equiv.Perm.sign σ • ∏ u, cKS (parentCoordinateCLM r z) (σ u) u)‖ =
          ‖PowerSeries.coeff j (∏ u, cKS (parentCoordinateCLM r z) (σ u) u)‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
      rw [hsg]; simpa using hprod Finset.univ (fun u => cKS (parentCoordinateCLM r z) (σ u) u) (fun u _ => hD _ _) j
    have hvarKS (M : Matrix (Fin r) (Fin r) ℂ) :
        (PowerSeries.map (eval₂Hom Complex.ofRealHom fun ij : Fin r × Fin r => M ij.1 ij.2)).mapMatrix
          (variableKernelSeries lo hi (n := Fin r)) = cKS M := by
      ext a b j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, PowerSeries.coeff_map]
      simp only [variableKernelSeries, cKS, PowerSeries.coeff_mk]
      change eval₂ Complex.ofRealHom (fun ij : Fin r × Fin r => M ij.1 ij.2) (matrixEntryPolynomial (kernelCoefficientPolynomial lo hi j) a b) =
        (Polynomial.aeval M (kernelCoefficientPolynomial lo hi j)) a b
      rw [Polynomial.aeval_eq_sum_range]
      simp only [matrixEntryPolynomial, eval₂_sum, eval₂_mul, eval₂_C, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      have hpow : ∀ (l : ℕ) (u v : Fin r), eval₂ Complex.ofRealHom (fun ij : Fin r × Fin r => M ij.1 ij.2) ((variableMatrix (Fin r) ^ l) u v) = (M ^ l) u v := by
        intro l; induction l with
        | zero => intro u v; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
        | succ l ih => intro u v; simp only [pow_succ, Matrix.mul_apply, eval₂_sum, eval₂_mul, ih, variableMatrix, eval₂_X]
      exact Finset.sum_congr rfl fun l _ => by rw [hpow]; rfl
    have hI (j : Fin r) :
        ‖eval₂ Complex.ofRealHom z (rename Sum.inl (parentInverseEntryPolynomial lo hi r m i j))‖ ≤
          |(intervalGeometricMean lo hi ^ (r + 1))⁻¹| *
            ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (4 * χ) ^ (r + 1)) *
            ∑' l : ℕ, ((l + 1 : ℕ) : ℝ) ^ (r + 1) * (intervalRho lo hi / η) ^ l := by
      have hren (f : Fin r × Fin r → parentInverseVariables r) (P : PowerSeries (MvPolynomial (Fin r × Fin r) ℝ)) :
          PowerSeries.map (eval₂Hom Complex.ofRealHom (z ∘ Sum.inl)) (PowerSeries.map (rename f).toRingHom P) =
            PowerSeries.map (eval₂Hom Complex.ofRealHom ((z ∘ Sum.inl) ∘ f)) P :=
        PowerSeries.ext fun l => by rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]; exact eval₂_rename ..
      have hcomb : PowerSeries.map (eval₂Hom Complex.ofRealHom (z ∘ Sum.inl)) (combinedVariableSeries r (fun _ : Fin 1 => r) lo hi i j) =
          cKS (currentCoordinateCLM r z) i j * (cKS (parentCoordinateCLM r z)).det := by
        have hinv : PowerSeries.map (eval₂Hom Complex.ofRealHom (z ∘ Sum.inl)) (inverseVariableSeries r (fun _ : Fin 1 => r) lo hi i j) =
            cKS (currentCoordinateCLM r z) i j := by
          rw [inverseVariableSeries, hren]; exact congrArg (fun K => K i j) (hvarKS (currentCoordinateCLM r z))
        have hdet : PowerSeries.map (eval₂Hom Complex.ofRealHom (z ∘ Sum.inl)) (determinantVariableSeries r (fun _ : Fin 1 => r) lo hi 0) =
            (cKS (parentCoordinateCLM r z)).det := by
          rw [determinantVariableSeries, hren]
          change PowerSeries.map (eval₂Hom Complex.ofRealHom fun ij : Fin r × Fin r => parentCoordinateCLM r z ij.1 ij.2)
            (variableKernelSeries lo hi).det = _
          rw [RingHom.map_det, hvarKS]
        simp only [combinedVariableSeries, map_mul, Fin.prod_univ_one, hinv, hdet]
      rw [eval₂_rename]
      simp only [parentInverseEntryPolynomial, truncationEntryPolynomial, eval₂_mul, eval₂_C, eval₂_sum,
        combinedCoefficientPolynomial, Fin.sum_univ_one]
      rw [norm_mul]
      change ‖(((intervalGeometricMean lo hi ^ (r + 1))⁻¹ : ℝ) : ℂ)‖ * _ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hsum_eq : ∑ l ∈ Finset.range (m + 1), eval₂ Complex.ofRealHom (z ∘ Sum.inl)
          (PowerSeries.coeff l (combinedVariableSeries r (fun _ : Fin 1 => r) lo hi i j)) =
          ∑ l ∈ Finset.range (m + 1), PowerSeries.coeff l (cKS (currentCoordinateCLM r z) i j * (cKS (parentCoordinateCLM r z)).det) :=
        Finset.sum_congr rfl fun l _ => by rw [← hcomb, PowerSeries.coeff_map]; rfl
      rw [hsum_eq]
      let A := (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (4 * χ) ^ (r + 1)
      have hcoeff (l : ℕ) : ‖PowerSeries.coeff l (cKS (currentCoordinateCLM r z) i j * (cKS (parentCoordinateCLM r z)).det)‖ ≤
          A * ((l + 1 : ℕ) : ℝ) ^ (r + 1) * (intervalRho lo hi / η) ^ l := by
        rw [mul_comm, PowerSeries.coeff_mul]
        simpa [RoughRegime.SeriesBounds.convolution, A, pow_succ, mul_assoc] using
          RoughRegime.SeriesBounds.convolution_coefficient_bound
            (fun u => PowerSeries.coeff u (cKS (parentCoordinateCLM r z)).det)
            (fun u => PowerSeries.coeff u (cKS (currentCoordinateCLM r z) i j))
            r l (intervalRho lo hi / η) ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (4 * χ) ^ r) (4 * χ)
            hq (by positivity) (by positivity) hdetBound (hK i j)
      have htsum : ‖∑ l ∈ Finset.range (m + 1), PowerSeries.coeff l (cKS (currentCoordinateCLM r z) i j * (cKS (parentCoordinateCLM r z)).det)‖ ≤
          A * ∑' l : ℕ, ((l + 1 : ℕ) : ℝ) ^ (r + 1) * (intervalRho lo hi / η) ^ l := by
        rw [← tsum_mul_left]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hcoeff l).trans ?_)
        simpa only [mul_assoc] using ((RoughRegime.SeriesBounds.weighted_geometric_summable (r + 1) (intervalRho lo hi / η) hq hq1).mul_left A).sum_le_tsum
          (Finset.range (m + 1)) fun _ _ => by positivity
      exact (mul_le_mul_of_nonneg_left htsum (abs_nonneg _)).trans_eq (by dsimp [A]; ring)
    have hzR (j : incrementVariables r) : ‖z j‖ ≤ L + 1 := by
      have hz₀ : ‖z₀‖ ≤ L := (pi_norm_le_iff_of_nonneg hL).mpr fun a => by
        have h1 : ‖z₀ a‖ ≤ ‖c.moments‖ := by simpa [z₀] using norm_le_pi_norm c.moments a
        exact h1.trans c.normBound
      exact (norm_le_pi_norm z j).trans ((norm_le_norm_sub_add z z₀).trans (by linarith [hz.le.trans (min_le_left _ _)]))
    have hpoly (P : MvPolynomial (incrementVariables r) ℝ) : ‖eval₂ Complex.ofRealHom z P‖ ≤ polynomialCoordinateBound P (L + 1) := by
      rw [eval₂_eq']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [norm_mul, norm_prod]; change ‖(P.coeff α : ℂ)‖ * ∏ j, ‖z j ^ α j‖ ≤ _
      rw [Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hzR j) _) (norm_nonneg _)
    simp only [incrementEntryPolynomial, eval₂_sum, eval₂_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq (by rw [← Finset.mul_sum]; rfl))
    rw [norm_mul]
    have hnum : ‖eval₂ Complex.ofRealHom z (numeratorPolynomial r T y j)‖ ≤
        polynomialCoordinateBound (rawNumeratorPolynomial r T false j) (L + 1) +
        Y * polynomialCoordinateBound (rawNumeratorPolynomial r T true j) (L + 1) := by
      simp only [numeratorPolynomial, eval₂_sub, eval₂_mul, eval₂_C]
      refine (norm_sub_le _ _).trans (add_le_add (hpoly _) ?_)
      rw [norm_mul]; change ‖(y : ℂ)‖ * _ ≤ _; rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hy (hpoly _) (norm_nonneg _) hY
    exact mul_le_mul (hI j) hnum (norm_nonneg _) (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
  let uFin := fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hd := congrArg (fun D => D v) ((ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left
    (x := uFin) (incrementFinVector_contDiff r lo hi T y m).contDiffAt (show (k : WithTop ℕ∞) ≤ ⊤ from le_top))
  change iteratedFDeriv ℝ k (fun x => eval x (incrementFinPolynomial r lo hi T y m i)) uFin v =
    (iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m) uFin v) i at hd
  rw [← hd]
  cases k with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      Fin.prod_univ_zero, incrementFinPolynomial, eval_rename]
    rw [show uFin ∘ Fintype.equivFin (incrementVariables r) = c.moments from funext fun j => by simp [uFin]]
    have hc := hnbhd z₀ (by simpa using hRad) i
    rwa [show eval₂ Complex.ofRealHom z₀ (incrementEntryPolynomial r lo hi T y m i) =
      (eval c.moments (incrementEntryPolynomial r lo hi T y m i) : ℂ) from (eval₂_comp Complex.ofRealHom c.moments _).symm,
      Complex.norm_real] at hc
  | succ k =>
    unfold inverseDerivativeRate
    refine real_polynomial_derivative_bound _ uFin _ _ hRad ?_ (Nat.succ_pos k) v
    intro z hz
    rw [complexify, eval_map, incrementFinPolynomial, eval₂_rename]
    refine hnbhd (z ∘ Fintype.equivFin (incrementVariables r)) ?_ i
    have he : z ∘ Fintype.equivFin (incrementVariables r) - z₀ =
        (z - fun j => (uFin j : ℂ)) ∘ Fintype.equivFin (incrementVariables r) := funext fun j => by simp [z₀, uFin]
    rw [he]
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg (z - fun j => (uFin j : ℂ)))).mpr
      fun j => norm_le_pi_norm (z - fun j => (uFin j : ℂ)) _).trans_lt hz

end NearlyMinimax
