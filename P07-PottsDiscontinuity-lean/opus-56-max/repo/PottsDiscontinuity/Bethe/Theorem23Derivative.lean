module

public import PottsDiscontinuity.Bethe.Theorem23Coordinates

/-! # The coordinate residual and its Frechet derivative -/

@[expose] public section

open scoped BigOperators

namespace PottsDiscontinuity.Bethe

/-- The residual in the first-half coordinates of the symmetric subspace. -/
noncomputable def discreteCoordinateResidual (Δ : ℝ) (N n : ℕ)
    (q : Fin (n / 2) → ℝ) : Fin (n / 2) → ℝ := fun i =>
  discreteBetheResidual Δ N n (discreteSymLift n q) (discreteHalfIndex n i)

theorem analyticAt_discreteCoordinateResidual {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (q : Fin (n / 2) → ℝ) :
    AnalyticAt ℝ (fun z  =>
      discreteCoordinateResidual z.1 N n z.2) (Δ, q) := by
  have hcoord (j : Fin n) : AnalyticAt ℝ
      (fun z  => discreteSymLift n z.2 j) (Δ, q) :=
    ((ContinuousLinearMap.proj j).analyticAt _).comp ((discreteSymLift n).toContinuousLinearMap.analyticAt _ |>.comp analyticAt_snd)
  apply AnalyticAt.pi
  intro i
  have hphase (j : Fin n) : AnalyticAt ℝ
      _ _ :=
    AnalyticAt.comp
      
      (f := fun z : ℝ × (Fin _ → ℝ) =>
        (z.1, discreteSymLift n z.2 (discreteHalfIndex n i), discreteSymLift n z.2 j))
      (analyticAt_theta hΔ _ _) (analyticAt_fst.prod (by fun_prop))
  change AnalyticAt ℝ (fun z : ℝ × (Fin _ → ℝ) =>
    discreteSymLift n z.2 _ -
      (2 * Real.pi * discreteBetheIndex n _ / N -
        (∑ j : Fin n, theta z.1 _
          _) / N)) _
  fun_prop

/-- Each column of the state Frechet derivative is the displayed source
Jacobian column, in the actual coordinates of the symmetric subspace. -/
theorem discreteCoordinateResidual_stateDerivative_column {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (q : Fin (n / 2) → ℝ) (i k : Fin (n / 2)) :
    (((fderiv ℝ (fun z  =>
      discreteCoordinateResidual z.1 N n z.2) (Δ, q)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin (n / 2) → ℝ))) (Pi.single k 1)) i =
      discreteBetheMatrixA Δ N n (discreteSymLift n q) i k := by
  let F := fun z : ℝ × (Fin _ → ℝ) => discreteCoordinateResidual z.1 N n z.2
  let e : Fin _ → ℝ := Pi.single k 1
  have hq : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    change HasDerivAt ((fun _  => q) + (fun t : ℝ => t • e)) e 0
    convert (hasDerivAt_const _ q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const e) using 1
    all_goals simp
  have hF  :=
    (analyticAt_discreteCoordinateResidual hΔ N n q).differentiableAt.hasFDerivAt
  have hF0 : HasFDerivAt F (fderiv ℝ F (Δ, q)) (Δ, q + (0 : ℝ) • e) := by
    grind [zero_smul]
  have hscalar := (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt _ (hF0.comp_hasDerivAt 0 ((hasDerivAt_const _ Δ).prodMk hq))
  have heq : (fun t  => F (Δ, q + t • e) i) =
      (fun t => discreteBetheResidual Δ N n
        (discreteBetheAffinePath (discreteSymLift n q) (discreteSymBasis n k) t)
        (discreteHalfIndex n i)) := by
    funext t
    unfold F discreteCoordinateResidual
    aesop
  change HasDerivAt (fun t => F _ i)
    _ 0 at hscalar
  rw [heq] at hscalar
  exact hscalar.unique (by grind [hasDerivAt_discreteBetheResidual_basis])

/-- Equality of the full state derivative and the source's matrix linear map. -/
theorem discreteCoordinateResidual_stateDerivative {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (q : Fin (n / 2) → ℝ) :
    (fderiv ℝ (fun z  =>
      discreteCoordinateResidual z.1 N n z.2) (Δ, q)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin (n / 2) → ℝ)) =
      (Matrix.toLin' (discreteBetheMatrixA Δ N n (discreteSymLift n q))).toContinuousLinearMap := by
  classical
  let D := (fderiv ℝ (fun z  =>
    discreteCoordinateResidual z.1 N n z.2) (Δ, q)).comp
      (ContinuousLinearMap.inr ℝ ℝ _)
  have hlin : D.toLinearMap = Matrix.toLin' (discreteBetheMatrixA Δ N n (discreteSymLift n q)) := by
    apply (Pi.basisFun ℝ _).ext
    intro k
    funext i
    simp 
    grind [discreteCoordinateResidual_stateDerivative_column]
  ext q' i
  exact congrFun (LinearMap.congr_fun hlin q') i

/-- Nonsingularity of the matrix supplies precisely the continuous linear
equivalence required by the analytic implicit function theorem. -/
theorem exists_discreteCoordinateResidual_stateEquiv {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (q : Fin (n / 2) → ℝ)
    (hdet : (discreteBetheMatrixA Δ N n (discreteSymLift n q)).det ≠ 0) :
    ∃ e : (Fin (n / 2) → ℝ) ≃L[ℝ] (Fin (n / 2) → ℝ),
      (fderiv ℝ (fun z  =>
        discreteCoordinateResidual z.1 N n z.2) (Δ, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin (n / 2) → ℝ)) =
        e := by
  classical
  let A := discreteBetheMatrixA Δ N n (discreteSymLift n q)
  let e := (Matrix.toLinearEquiv (Pi.basisFun ℝ _) A
    (isUnit_iff_ne_zero.mpr hdet)).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  rw [discreteCoordinateResidual_stateDerivative hΔ]
  rfl

end PottsDiscontinuity.Bethe
