module

public import HypoellipticAleksandrov.Parabolic.Jacobian

/-!
# Local parabolic normal-map Jacobian

This module localizes the pointwise normal-map differential and determinant
calculation from `Parabolic.Jacobian` to a `ContDiffAt ℝ 2` hypothesis.  It
uses no geometric, contact-set, or global regularity assumption.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open scoped BigOperators MatrixOrder
open Matrix

/-- A `C²` germ supplies the displayed Fréchet derivative of its parabolic
normal map at its base point. -/
theorem parabolicNormalMap_hasFDerivAt_of_contDiffAt {d : ℕ} {u : TimeVelocity d → ℝ} {y₀}
    {z : TimeVelocity d} (hu : ContDiffAt ℝ 2 u z) :
    HasFDerivAt (parabolicNormalMap u y₀)
      (parabolicNormalMapDerivative u y₀ z) z := by
  have hu' :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hg' :=
    (show DifferentiableAt ℝ (velocityGradient u) z from by
        rw [differentiableAt_pi]
        intro i
        exact ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
          (by norm_num)).hasFDerivAt
  refine (hu'.sub ?_).prodMk hg'
  refine HasFDerivAt.fun_sum fun i _hi ↦ ?_
  exact ((ContinuousLinearMap.proj i).hasFDerivAt.comp z hg').fun_mul (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ ℝ (PDE.Vec d))).hasFDerivAt.sub_const (y₀ i))

/-! ## Private time-first coordinate calculation -/

private def timeFirstCoordinates (d : ℕ) :
    TimeVelocity d ≃L[ℝ] ((Fin 1 ⊕ Fin d) → ℝ) :=
  ((ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (PDE.Vec d))).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin d)
      (fun _ ↦ ℝ)).symm

section
variable {d : ℕ}

private def timeFirstCoordinateConjugate (L : TimeVelocity d →L[ℝ] TimeVelocity d) :
    ((Fin 1 ⊕ Fin d) → ℝ) →L[ℝ] ((Fin 1 ⊕ Fin d) → ℝ) :=
  (timeFirstCoordinates d).toContinuousLinearMap.comp
    (L.comp (timeFirstCoordinates d).symm.toContinuousLinearMap)

private def timeFirstCoordinateMatrix (L : TimeVelocity d →L[ℝ] TimeVelocity d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  LinearMap.toMatrix' (timeFirstCoordinateConjugate L).toLinearMap

section
variable (L : TimeVelocity d →L[ℝ] TimeVelocity d)

private theorem det_timeFirstCoordinateMatrix :
    (timeFirstCoordinateMatrix L).det = L.det := by
  calc
    (timeFirstCoordinateMatrix L).det = (timeFirstCoordinateConjugate L).det := by
      simp [timeFirstCoordinateMatrix]
    _ = L.det :=
      LinearMap.det_conj L.toLinearMap (timeFirstCoordinates d).toLinearEquiv

private theorem det_timeFirstCoordinateMatrix_eq_det_coordinateMatrix :
    (timeFirstCoordinateMatrix L).det = (coordinateMatrix L).det := by
  rw [det_timeFirstCoordinateMatrix, det_coordinateMatrix]

end

end

/-! ## Private determinant-one row operation -/

private def scalarBlock (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ a

section
variable {d : ℕ}

private def rowBlock (r : PDE.Vec d) :
    Matrix (Fin 1) (Fin d) ℝ := fun _ i ↦ r i

private def colBlock (q : PDE.Vec d) :
    Matrix (Fin d) (Fin 1) ℝ := fun i _ ↦ q i

private def rawVelocityJacobian (u : TimeVelocity d → ℝ) (z : TimeVelocity d) :
    PDE.Mat d :=
  fun i j ↦ fderiv ℝ (velocityGradient u) z (0, Pi.single j 1) i

private def rowMulMatrix (r : PDE.Vec d) (H : PDE.Mat d) :
    Matrix (Fin 1) (Fin d) ℝ :=
  fun _ j ↦ ∑ i, r i * H i j

private def normalBlock (a : ℝ) (q r : PDE.Vec d) (H : PDE.Mat d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (scalarBlock (a - PDE.vecDot r q)) (-(rowMulMatrix r H))
    (colBlock q) H

private def normalRowOperation (r : PDE.Vec d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 (rowBlock r) 0 1

private theorem det_normalBlock a q r (H : PDE.Mat d) :
    (normalBlock a q r H).det = a * H.det := by
  calc
    (normalBlock a q r H).det =
        (normalRowOperation r * normalBlock a q r H).det := by
      rw [Matrix.det_mul, show (normalRowOperation r).det = 1 from by
          simp [normalRowOperation]]
      ring
    _ = (Matrix.fromBlocks (scalarBlock a) 0 (colBlock q) H).det := by
      rw [(show normalRowOperation r * normalBlock a q r H = Matrix.fromBlocks (scalarBlock a) 0 (colBlock q) H from by
          simp only [normalRowOperation, normalBlock, Matrix.fromBlocks_multiply,
            Matrix.one_mul, Matrix.zero_mul, zero_add]
          congr 1
          · ext ⟨⟩ ⟨⟩
            simp [scalarBlock, rowBlock, colBlock, Matrix.mul_apply, PDE.vecDot]
          · ext ⟨⟩ j
            simp [rowBlock, rowMulMatrix, Matrix.mul_apply])]
    _ = a * H.det := by
      simp [scalarBlock]

end

/-! ## Private coordinate bridge for the local derivative -/

section
variable {d : ℕ}

private theorem timeFirstCoordinates_apply_time x :
    timeFirstCoordinates d x (Sum.inl 0) = x.1 := rfl

private theorem timeFirstCoordinates_apply_velocity x i :
    timeFirstCoordinates d x (Sum.inr i) = x.2 i := rfl

private theorem timeFirstCoordinates_symm_time :
    (timeFirstCoordinates d).symm (Pi.single (Sum.inl 0) 1) = (1, 0) := rfl

private theorem timeFirstCoordinates_symm_velocity j :
    (timeFirstCoordinates d).symm (Pi.single (Sum.inr j) 1) =
      (0, Pi.single j 1) := by
  apply (timeFirstCoordinates d).injective
  rw [(timeFirstCoordinates d).apply_symm_apply]
  ext i
  rcases i with i | i
  · rfl
  · simp [timeFirstCoordinates_apply_velocity, Pi.single_apply]

private theorem timeFirstCoordinateMatrix_apply L
    i j :
    timeFirstCoordinateMatrix L i j =
      timeFirstCoordinates d (L ((timeFirstCoordinates d).symm (Pi.single j 1))) i := rfl

section
variable {u : TimeVelocity d → ℝ}

section
variable (z : TimeVelocity d) (hu : ContDiffAt ℝ 2 u z)
include hu

private theorem rawVelocityJacobian_eq_velocityHessian_of_contDiffAt :
    rawVelocityJacobian u z = velocityHessian u z := by
  ext i j
  calc
    rawVelocityJacobian u z i j =
        fderiv ℝ (fderiv ℝ u) z (0, Pi.single j 1) (0, Pi.single i 1) :=
      (by
        let ei : TimeVelocity d := (0, Pi.single i 1)
        have hDu :=
          (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hcomponent := by
          simpa using (hDu.hasFDerivAt.clm_apply (hasFDerivAt_const ei z)).fderiv
        have hcomponents : ∀ k,
            DifferentiableAt ℝ (fderiv ℝ u · (0, Pi.single k 1)) z := by
          intro k
          exact ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
            (by norm_num)
        change
          (fderiv ℝ (fun x ↦ fun k ↦
            fderiv ℝ u x (0, Pi.single k 1)) z) (0, Pi.single j 1) i = _
        rw [fderiv_pi hcomponents]
        simp [ContinuousLinearMap.pi_apply]
        rw [show fderiv ℝ (fderiv ℝ u · (0, Pi.single i 1)) z =
            (fderiv ℝ (fderiv ℝ u) z).flip (0, Pi.single i 1) by exact hcomponent]
        rfl)
    _ = fderiv ℝ (fderiv ℝ u) z (0, Pi.single i 1) (0, Pi.single j 1) :=
      (hu.isSymmSndFDerivAt (by norm_num)).eq
        (0, Pi.single j 1) (0, Pi.single i 1)
    _ = velocityHessian u z i j := rfl

end

private theorem timeFirstCoordinateMatrix_parabolicNormalMapDerivative_raw y₀ (z : TimeVelocity d) :
    timeFirstCoordinateMatrix (parabolicNormalMapDerivative u y₀ z) =
      normalBlock (timeDerivative u z)
        (fun i ↦ fderiv ℝ (velocityGradient u) z (1, 0) i)
        (z.2 - y₀) (rawVelocityJacobian u z) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i
    fin_cases j
    simp [timeFirstCoordinateMatrix_apply, timeFirstCoordinates_symm_time,
      timeFirstCoordinates_apply_time, parabolicNormalMapDerivative,
      normalBlock, scalarBlock, PDE.vecDot, timeDerivative]
  · fin_cases i
    simp [timeFirstCoordinateMatrix_apply, timeFirstCoordinates_symm_velocity,
      timeFirstCoordinates_apply_time, parabolicNormalMapDerivative,
      normalBlock, rowMulMatrix, rawVelocityJacobian, velocityGradient]
    rw [Finset.sum_add_distrib]
    have hsingle :
        (∑ x : Fin d, (fderiv ℝ u z) (0, Pi.single x 1) *
          (Pi.single j 1 : PDE.Vec d) x) =
          (fderiv ℝ u z) (0, Pi.single j 1) := by
      simp [Pi.single_apply]
    rw [hsingle]
    ring
  · fin_cases j
    rfl
  · simp [timeFirstCoordinateMatrix_apply, timeFirstCoordinates_symm_velocity,
      timeFirstCoordinates_apply_velocity, parabolicNormalMapDerivative,
      normalBlock, rawVelocityJacobian]

end

end

/-! ## Determinant-weighted pointwise source bound -/

/-- At a locally `C²` point, the parabolic normal-map Jacobian is bounded by
the positive source part with the exact determinant weight. -/
theorem abs_det_fderiv_parabolicNormalMap_le_source_of_signs {d : ℕ} {A} {F u : TimeVelocity d → ℝ}
    {y₀} {z}
    (hu : ContDiffAt ℝ 2 u z)
    (ht : 0 ≤ timeDerivative u z)
    (hH : (-velocityHessian u z).PosSemidef)
    (hA : (coefficientAt A z).PosDef)
    (hsub : parabolicOperator A u z ≤ F z) :
    |((fderiv ℝ (parabolicNormalMap u y₀) z).det)| ≤
      (max (F z) 0) ^ (d + 1) /
        (((d + 1) ^ (d + 1)) * (coefficientAt A z).det) := by
  have hsource := hsub
  rw [show parabolicOperator A u z = timeDerivative u z + (coefficientAt A z * (-velocityHessian u z)).trace from by
      calc
        parabolicOperator A u z =
            timeDerivative u z - matrixContraction (coefficientAt A z) (velocityHessian u z) :=
          rfl
        _ = timeDerivative u z +
            matrixContraction (coefficientAt A z) (-velocityHessian u z) := by
          rw [matrixContraction_neg_right]
          ring
        _ = timeDerivative u z +
            (coefficientAt A z * (-velocityHessian u z)).trace := by
          rw [matrixContraction_eq_trace_mul_of_isSymm _ _ (show (velocityHessian u z).IsSymm from by
              refine Matrix.IsSymm.ext ?_
              intro i j
              exact (hu.isSymmSndFDerivAt (by norm_num)).eq
                  (0, Pi.single j 1) (0, Pi.single i 1)).neg]] at hsource
  have hsum_nonneg :=
    add_nonneg ht (trace_mul_nonneg_of_posDef_posSemidef _ _ hA hH)
  have hdet_pos := hA.det_pos
  have hmean := HypoellipticAleksandrov.det_mul_time_det_le_arith_mean_pow d
    (coefficientAt A z) (-velocityHessian u z) (timeDerivative u z) hA hH ht
  have hmatrix_div :
      timeDerivative u z * (-velocityHessian u z).det ≤
        ((timeDerivative u z +
            (coefficientAt A z * (-velocityHessian u z)).trace) / ((d : ℝ) + 1)) ^
            (d + 1) / (coefficientAt A z).det := by
    rw [le_div_iff₀ hdet_pos]
    calc
      timeDerivative u z * (-velocityHessian u z).det * (coefficientAt A z).det =
          (coefficientAt A z).det * timeDerivative u z * (-velocityHessian u z).det := by
        ring
      _ ≤ ((timeDerivative u z +
          (coefficientAt A z * (-velocityHessian u z)).trace) / ((d : ℝ) + 1)) ^
          (d + 1) := hmean
  have hden_pos : 0 < (d : ℝ) + 1 := by positivity
  have hpow :=
    pow_le_pow_left₀ (div_nonneg hsum_nonneg hden_pos.le)
      ((div_le_div_iff_of_pos_right hden_pos).mpr hsource) (d + 1)
  calc
    |(fderiv ℝ (parabolicNormalMap u y₀) z).det| =
        timeDerivative u z * (-velocityHessian u z).det :=
      (by
        rw [(parabolicNormalMap_hasFDerivAt_of_contDiffAt hu).fderiv]
        rw [← det_coordinateMatrix]
        rw [← det_timeFirstCoordinateMatrix_eq_det_coordinateMatrix]
        rw [show timeFirstCoordinateMatrix (parabolicNormalMapDerivative u y₀ z) = normalBlock (timeDerivative u z) (fderiv ℝ (velocityGradient u) z (1, 0)) (z.2 - y₀) (velocityHessian u z) from by
            rw [timeFirstCoordinateMatrix_parabolicNormalMapDerivative_raw,
              rawVelocityJacobian_eq_velocityHessian_of_contDiffAt z hu]]
        let H := velocityHessian u z
        have hdet := Matrix.PosSemidef.det_nonneg hH
        have habs : |H.det| = (-H).det := by
          calc
            |H.det| = |(-H).det| := by rw [Matrix.det_neg, abs_mul]; simp
            _ = (-H).det := abs_of_nonneg hdet
        rw [det_normalBlock, abs_mul, abs_of_nonneg ht, habs])
    _ ≤ ((timeDerivative u z +
          (coefficientAt A z * (-velocityHessian u z)).trace) / ((d : ℝ) + 1)) ^
          (d + 1) / (coefficientAt A z).det := hmatrix_div
    _ ≤ (F z / ((d : ℝ) + 1)) ^ (d + 1) / (coefficientAt A z).det :=
      div_le_div_of_nonneg_right hpow hdet_pos.le
    _ = F z ^ (d + 1) /
        (((d : ℝ) + 1) ^ (d + 1) * (coefficientAt A z).det) := by
      rw [div_pow, div_div]
    _ = max (F z) 0 ^ (d + 1) /
        (((d : ℝ) + 1) ^ (d + 1) * (coefficientAt A z).det) := by
      rw [max_eq_left (hsum_nonneg.trans hsource)]

end HypoellipticAleksandrov.Parabolic
