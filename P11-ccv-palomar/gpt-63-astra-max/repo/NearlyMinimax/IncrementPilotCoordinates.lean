module

public import NearlyMinimax.DyadicFit

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! One fixed finite original-observation feature vector realizes every
anchor-dependent current/parent pilot input as a continuous linear image.
The deterministic root parent is realized by an explicit constant coordinate. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

section
variable (d ℓ j : ℕ)

abbrev DyadicGlobalDimension :=
  Fintype.card (PilotBasisIndex (Fintype.card (DyadicPilotLabelIndex d j)) d (2 * ℓ))

abbrev IncrementGlobalIndex :=
  Unit ⊕ (Fin (DyadicGlobalDimension d ℓ j) ⊕ Fin (DyadicGlobalDimension d ℓ (j - 1)))

end

variable {d ℓ n : ℕ} {C : ModelConstants d} (θ : RegressionParameter d)
  (hθ : Admissible C θ) (j : ℕ) (x : Covariate d) (a : IncrementGlobalIndex d ℓ j)
  (z : Observation d)

def incrementGlobalFeature : ℝ :=
  match a with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => pilotRawVector (ℓ := 2 * ℓ) (dyadicPilotLabel j) z i
  | Sum.inr (Sum.inr i) => pilotRawVector (ℓ := 2 * ℓ) (dyadicPilotLabel (j - 1)) z i

def incrementGlobalVector :
    Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ :=
  fun a => incrementGlobalFeature j ((Fintype.equivFin (IncrementGlobalIndex d ℓ j)).symm a) z

def incrementGlobalMean :
    Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ :=
  fun a => ∫ z, incrementGlobalVector (ℓ := ℓ) j z a ∂observationLaw θ

theorem incrementGlobalFeature_measurable : Measurable (incrementGlobalFeature j a) := by
  cases a with
  | inl _ => exact measurable_const
  | inr a =>
    cases a <;> exact pilotBasisFeature_measurable _ (dyadicPilotLabel_measurable _) _

theorem incrementGlobalVector_measurable :
    Measurable (incrementGlobalVector (d := d) (ℓ := ℓ) j) :=
  measurable_pi_iff.mpr (fun _ => incrementGlobalFeature_measurable j _)

include hθ in
theorem incrementGlobalFeature_memLp_two : MemLp (incrementGlobalFeature j a) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  cases a with
  | inl _ => exact memLp_const _
  | inr a =>
    cases a <;> exact pilotBasisFeature_memLp_two hθ _ (dyadicPilotLabel_measurable _)

def incrementGlobalCurrent :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ]
      (Fin (DyadicGlobalDimension d ℓ j) → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj
    ((Fintype.equivFin (IncrementGlobalIndex d ℓ j)) (Sum.inr (Sum.inl i))))

def incrementGlobalParent :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ]
      (Fin (DyadicGlobalDimension d ℓ (j - 1)) → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj
    ((Fintype.equivFin (IncrementGlobalIndex d ℓ j)) (Sum.inr (Sum.inr i))))

def incrementGlobalOne :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj ((Fintype.equivFin (IncrementGlobalIndex d ℓ j)) (Sum.inl ()))

@[simp] theorem incrementGlobalCurrent_raw :
    incrementGlobalCurrent (ℓ := ℓ) j (incrementGlobalVector j z) =
      pilotRawVector (ℓ := 2 * ℓ) (dyadicPilotLabel j) z := by
  funext i
  simp [incrementGlobalCurrent, incrementGlobalVector, incrementGlobalFeature]

@[simp] theorem incrementGlobalParent_raw :
    incrementGlobalParent (ℓ := ℓ) j (incrementGlobalVector j z) =
      pilotRawVector (ℓ := 2 * ℓ) (dyadicPilotLabel (j - 1)) z := by
  funext i
  simp [incrementGlobalParent, incrementGlobalVector, incrementGlobalFeature]

@[simp] theorem incrementGlobalOne_raw :
    incrementGlobalOne (ℓ := ℓ) j (incrementGlobalVector j z) = 1 := by
  simp [incrementGlobalOne, incrementGlobalVector, incrementGlobalFeature]

def preconditionedPilotCoordinate
    (a : LocalPilotIndex d ℓ) : (Fin (DyadicGlobalDimension d ℓ j) → ℝ) →L[ℝ] ℝ :=
  ∑ β : AnchoredIndex d ℓ, (dyadicKnownGram j x)⁻¹ (localPilotRow a) β •
    dyadicPilotCoordinate j x (localPilotReplaceRow a β)

@[simp] theorem preconditionedPilotCoordinate_raw
    (a : LocalPilotIndex d ℓ) (z : Observation d) :
    preconditionedPilotCoordinate j x a (pilotRawVector (dyadicPilotLabel j) z) =
      preconditionedPilotFeature j x a z := by
  simp [preconditionedPilotCoordinate, preconditionedPilotFeature, smul_eq_mul,
    dyadicPilotCoordinate_raw_apply]

def incrementPilotFreeCoordinate
    (a : incrementVariables (anchoredDimension d ℓ)) :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ] ℝ :=
  match a with
  | Sum.inl (Sum.inl it) =>
    (preconditionedPilotCoordinate j x (Sum.inl (anchoredFinIndex it.1, anchoredFinIndex it.2))).comp
      (incrementGlobalCurrent j)
  | Sum.inl (Sum.inr it) =>
    if j = 0 then (if it.2.1 = it.2.2 then incrementGlobalOne j else 0) else
      (preconditionedPilotCoordinate (j - 1) x (Sum.inl (anchoredFinIndex it.2.1, anchoredFinIndex it.2.2))).comp
        (incrementGlobalParent j)
  | Sum.inr pri =>
    if pri.1 && (j == 0) then 0 else
      if pri.1 then
        (preconditionedPilotCoordinate (j - 1) x
          (if pri.2.1 then Sum.inr (Sum.inr (anchoredFinIndex pri.2.2))
            else Sum.inr (Sum.inl (anchoredFinIndex pri.2.2)))).comp (incrementGlobalParent j)
      else
        (preconditionedPilotCoordinate j x
          (if pri.2.1 then Sum.inr (Sum.inr (anchoredFinIndex pri.2.2))
            else Sum.inr (Sum.inl (anchoredFinIndex pri.2.2)))).comp (incrementGlobalCurrent j)

def incrementPilotCoordinate :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ]
      (Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ) :=
  ContinuousLinearMap.pi (fun a => incrementPilotFreeCoordinate j x
    ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a))

theorem incrementPilotFreeCoordinate_raw
    {a : incrementVariables (anchoredDimension d ℓ)} {z : Observation d} :
    incrementPilotFreeCoordinate j x a (incrementGlobalVector j z) = dyadicIncrementFeature j x a z := by
  cases a with
  | inl a =>
    cases a with
    | inl a =>
      rcases a with ⟨i, t⟩
      simp [incrementPilotFreeCoordinate, dyadicIncrementFeature]
    | inr a =>
      by_cases hj : j = 0
      · by_cases hit : a.2.1 = a.2.2 <;> simp [incrementPilotFreeCoordinate, dyadicIncrementFeature, hj, hit]
      · simp [incrementPilotFreeCoordinate, dyadicIncrementFeature, hj]
  | inr a =>
    rcases a with ⟨parent, response, i⟩
    cases parent <;> cases response <;> by_cases hj : j = 0
    all_goals simp [incrementPilotFreeCoordinate, dyadicIncrementFeature, hj]

@[simp] theorem incrementPilotCoordinate_raw :
    incrementPilotCoordinate j x (incrementGlobalVector j z) = dyadicIncrementRawVector (ℓ := ℓ) j x z := by
  funext a
  exact incrementPilotFreeCoordinate_raw j x

include hθ

/-- Actual original-law population integration commutes with the exact
global-coordinate map. This is the common mean needed by field covariance. -/
theorem incrementPilotCoordinate_mean :
    incrementPilotCoordinate (ℓ := ℓ) j x (incrementGlobalMean θ j) = dyadicIncrementRawMean θ j x := by
  let := observationLaw_isProbability C θ hθ
  have hi := (KernelMomentBounds.vector_memLp_two (X := incrementGlobalVector (ℓ := ℓ) j)
      (incrementGlobalVector_measurable j) (fun a => incrementGlobalFeature_memLp_two θ hθ j _)).integrable (by norm_num)
  have hm : (∫ z, incrementGlobalVector (ℓ := ℓ) j z ∂observationLaw θ) = incrementGlobalMean θ j := by
    funext a
    exact ((ContinuousLinearMap.proj a :
      (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ] ℝ).integral_comp_comm hi).symm
  rw [← hm, ← (incrementPilotCoordinate (ℓ := ℓ) j x).integral_comp_comm hi]
  simp only [incrementPilotCoordinate_raw]
  funext a
  simpa only [ContinuousLinearMap.proj_apply, incrementPilotCoordinate_raw,
    dyadicIncrementRawMean] using ((ContinuousLinearMap.proj a :
    (Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ) →L[ℝ] ℝ).integral_comp_comm
    ((incrementPilotCoordinate (ℓ := ℓ) j x).integrable_comp hi)).symm

theorem incrementGlobalVector_sample_facts :
    iIndepFun (fun i (z : Fin n → Observation d) => incrementGlobalVector (ℓ := ℓ) j (z i)) (sampleLaw θ n) ∧
    (∀ i : Fin n, Measurable (fun z : Fin n → Observation d => incrementGlobalVector (ℓ := ℓ) j (z i))) ∧
    (∀ i t : Fin n, IdentDistrib
      (fun z : Fin n → Observation d => incrementGlobalVector (ℓ := ℓ) j (z i))
      (fun z : Fin n → Observation d => incrementGlobalVector (ℓ := ℓ) j (z t)) (sampleLaw θ n) (sampleLaw θ n)) ∧
    (∀ (i : Fin n) a, MemLp (fun z : Fin n → Observation d => incrementGlobalVector (ℓ := ℓ) j (z i) a)
      2 (sampleLaw θ n)) ∧
    (∀ (i : Fin n) a, (∫ z : Fin n → Observation d, incrementGlobalVector (ℓ := ℓ) j (z i) a ∂sampleLaw θ n) =
      incrementGlobalMean θ j a) := by
  let := observationLaw_isProbability C θ hθ
  have hm := incrementGlobalVector_measurable (d := d) (ℓ := ℓ) j
  have hp (i : Fin n) : MeasurePreserving (fun z : Fin n → Observation d => z i)
      (sampleLaw θ n) (observationLaw θ) := measurePreserving_eval _ i
  refine ⟨iIndepFun_pi (fun _ : Fin n => hm.aemeasurable),
    fun i => hm.comp (measurable_pi_apply i), ?_, ?_, ?_⟩
  · intro i t
    have ht : IdentDistrib (fun z : Fin n → Observation d => z i)
        (fun z : Fin n → Observation d => z t) (sampleLaw θ n) (sampleLaw θ n) :=
      ⟨(hp i).aemeasurable, (hp t).aemeasurable, (hp i).map_eq.trans (hp t).map_eq.symm⟩
    exact ht.comp hm
  · intro i a
    exact (incrementGlobalFeature_memLp_two θ hθ j _).comp_measurePreserving (hp i)
  · intro i a
    exact integral_comp_eval (μ := fun _ : Fin n => observationLaw θ) (i := i)
      ((incrementGlobalFeature_measurable j
        ((Fintype.equivFin (IncrementGlobalIndex d ℓ j)).symm a)).aestronglyMeasurable)
end

section
/-! Actual pre-centering parent-cell support and original weighted-pair
design localization. These are the geometric inputs of U7. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

section
variable {d ℓ : ℕ} {j : ℕ} {x : Covariate d} {a : LocalPilotIndex d ℓ} {z : Observation d}

theorem preconditionedPilotFeature_zero_off_cell
    (hz : z.1 ∉ dyadicPilotCell j x) :
    preconditionedPilotFeature j x a z = 0 := by
  simp [preconditionedPilotFeature, dyadicPilotFeature, hz]

theorem dyadicIncrementRawVector_zero_off_parent
    (hz : z.1 ∉ dyadicPilotCell (j - 1) x) :
    dyadicIncrementRawVector (ℓ := ℓ) j x z = 0 := by
  have hj : j ≠ 0 := by
    intro h
    subst j
    apply hz
    change regularGridCell (by positivity) z.1 = @regularGridCell _ 1 (by positivity) x
    exact Subsingleton.elim _ _
  have hcur := fun h => hz (dyadicPilotCell_subset_parent h)
  funext a
  change dyadicIncrementFeature j x
    ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) z = 0
  generalize (Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a = v
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      rcases v with ⟨i, t⟩
      exact preconditionedPilotFeature_zero_off_cell hcur
    | inr v =>
      simpa only [dyadicIncrementFeature, if_neg hj] using
        preconditionedPilotFeature_zero_off_cell hz
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    cases parent <;> cases response
    all_goals first
      | simpa [dyadicIncrementFeature, hj] using
          preconditionedPilotFeature_zero_off_cell hcur
      | simpa [dyadicIncrementFeature, hj] using
          preconditionedPilotFeature_zero_off_cell hcur
      | simpa [dyadicIncrementFeature, hj] using
          preconditionedPilotFeature_zero_off_cell hz
      | simpa [dyadicIncrementFeature, hj] using
          preconditionedPilotFeature_zero_off_cell hz

end

variable {d ℓ k : ℕ} (hk : 0 < k) {j : ℕ} {x y : Covariate d}
  (hcell : dyadicPilotLabel (j - 1) x ≠ dyadicPilotLabel (j - 1) y)
  (H G : ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ) ℝ)
  (z : Fin k → Observation d)

theorem dyadic_increment_raw_kernel_zero_off_parent
    (i : Fin k) (hz : (z i).1 ∉ dyadicPilotCell (j - 1) x) :
    H (fun t => dyadicIncrementRawVector j x (z t)) = 0 :=
  H.map_coord_zero i (dyadicIncrementRawVector_zero_off_parent hz)

include hk hcell in
/-- Raw derivative kernels on different actual parent cells are orthogonal
before any centering. No covariance orthogonality is postulated. -/
theorem dyadic_increment_raw_kernels_disjoint :
    H (fun t => dyadicIncrementRawVector j x (z t)) *
      G (fun t => dyadicIncrementRawVector j y (z t)) = 0 := by
  let i : Fin k := ⟨0, hk⟩
  by_cases hz : (z i).1 ∈ dyadicPilotCell (j - 1) x
  · rw [dyadic_increment_raw_kernel_zero_off_parent G z i (by
          intro h
          apply hcell
          exact ((dyadicPilotLabel_eq_iff (j - 1) x (z i).1).mpr hz).symm.trans
            ((dyadicPilotLabel_eq_iff (j - 1) y (z i).1).mpr h)), mul_zero]
  · rw [dyadic_increment_raw_kernel_zero_off_parent H z i hz, zero_mul]

/-- Each actual parent-anchor block has weighted-pair mass at most
`p₊² / K_parent`, the localization gain required by U7. -/
theorem regularPairDesignMeasure_parent_block_mass (C : ModelConstants d)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k : ℕ) (hk : 0 < k) (j : ℕ)
    (c : Fin d → Fin ((2 : ℕ) ^ (j - 1))) :
    (regularPairDesignMeasure θ k hk).real
      {w : Covariate d × Covariate d | regularGridCell (by positivity) w.1 = c} ≤
        C.densityUpper ^ 2 / dyadicPilotScale d (j - 1) := by
  let := cubeVolume_isProbability d
  let A := (regularGridCell (by positivity)) ⁻¹' {c}
  have hfirst : (regularPairDesignMeasure θ k hk).real (Prod.fst ⁻¹' A) ≤
      C.densityUpper ^ 2 * (cubeVolume d).real A := by
    rw [← map_measureReal_apply measurable_fst
      (measurableSet_singleton c |>.preimage (regular_grid_cell_measurable _))]
    have ht := ENNReal.toReal_mono
      (show (ENNReal.ofReal (C.densityUpper ^ 2) • cubeVolume d) A ≠ ⊤ by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (cubeVolume d) A))
      (regularPairDesignMeasure_fst_cube_le hθ hk A)
    simpa only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)] using ht
  have hvol : (cubeVolume d).real A ≤ (1 / ((2 : ℝ) ^ (j - 1))) ^ d := by
    have hv := regular_grid_fiber_volume_le (by positivity) c
    simpa [measureReal_def, A, ENNReal.toReal_pow, Nat.cast_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (((2 : ℕ) ^ (j - 1) : ℕ) : ℝ))] using ENNReal.toReal_mono (by finiteness :
          ENNReal.ofReal (1 / (((2 : ℕ) ^ (j - 1) : ℕ) : ℝ)) ^ d ≠ ⊤) hv
  apply hfirst.trans
  apply (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)).trans_eq
  simp only [dyadicPilotScale, div_pow, one_pow, div_eq_mul_inv, one_mul, inv_pow]
end

section
/-! Exact global derivative kernels for the actual unbiased dyadic pilot.
They preserve the actual local raw energies and parent support, and their
centered factorial expansion is exactly the original polynomial pilot error. -/

open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
  (j : ℕ) (x : Covariate d) (y : ℝ) (m : ℕ) (row : Fin (anchoredDimension d C.order) → ℝ)
  (k : ℕ) (z : Fin k → Observation d)

def dyadicIncrementKernel :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Fin (Fintype.card (IncrementGlobalIndex d C.order j)) → ℝ) ℝ :=
  (iteratedFDeriv ℝ k (incrementFinScalar
    C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
      (dyadicIncrementRawMean θ j x)).compContinuousLinearMap
        (fun _ => incrementPilotCoordinate j x)

theorem dyadicIncrementKernel_raw :
    dyadicIncrementKernel C θ j x y m row k (fun i => incrementGlobalVector j (z i)) =
      iteratedFDeriv ℝ k (incrementFinScalar
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
        (dyadicIncrementRawMean θ j x) (fun i => dyadicIncrementRawVector j x (z i)) := by
  simp [dyadicIncrementKernel, ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem dyadicIncrementKernel_symmetric
    (σ : Equiv.Perm (Fin k)) (v : Fin k → Fin (Fintype.card (IncrementGlobalIndex d C.order j)) → ℝ) :
    dyadicIncrementKernel C θ j x y m row k (fun i => v (σ i)) =
      dyadicIncrementKernel C θ j x y m row k v := by
  let F := rowIncrementPolynomial C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m row
  have hF : (fun z => eval z F) = incrementFinScalar
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row := by
    funext z
    exact rowIncrementPolynomial_eval _ _ _ _ _ _
  simp only [dyadicIncrementKernel, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [← hF]
  exact (AnalyticOnNhd.eval_mvPolynomial F).analyticOn.iteratedFDeriv_comp_perm
    (fun i => incrementPilotCoordinate j x (v i)) σ

theorem dyadicIncrementKernel_disjoint
    (hk : 0 < k) (x v : Covariate d)
    (hxv : dyadicPilotLabel (j - 1) x ≠ dyadicPilotLabel (j - 1) v)
    (y t : ℝ) (m l : ℕ) (row s : Fin (anchoredDimension d C.order) → ℝ)
    (z : Fin k → Observation d) :
    dyadicIncrementKernel C θ j x y m row k (fun i => incrementGlobalVector j (z i)) *
      dyadicIncrementKernel C θ j v t l s k (fun i => incrementGlobalVector j (z i)) = 0 := by
  rw [dyadicIncrementKernel_raw, dyadicIncrementKernel_raw]
  exact dyadic_increment_raw_kernels_disjoint hk hxv _ _ z

/-- Exact translation of the original coefficient pilot to a single fixed
global feature vector, with no covariance or mean premise. -/
theorem dyadicPolynomialPilot_centered_global
    [Nonempty (AnchoredIndex d C.order)] (θ : RegressionParameter d) (hθ : Admissible C θ)
    (n j : ℕ) {x : Covariate d} (y : ℝ) (m : ℕ)
    {row : Fin (anchoredDimension d C.order) → ℝ}
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n) {z : Fin n → Observation d} :
    LiftL2.centeredKernelExpansion 0
      (fun r : Fin (m + anchoredDimension d C.order + 1) =>
        dyadicIncrementKernel C θ j x y m row (r.val + 1))
      (fun i z => incrementGlobalVector j (z i) - incrementGlobalMean θ j) z =
      dyadicPolynomialPilot C n j x y m row z -
        incrementFinScalar C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) y m row (dyadicIncrementRawMean θ j x) := by
  let F := rowIncrementPolynomial C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m row
  have hF : (fun z => eval z F) = incrementFinScalar
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row := by
    funext z
    exact rowIncrementPolynomial_eval _ _ _ _ _ _
  change _ = RoughRegime.Upper.polynomialLift F
    (fun i (z : Fin n → Observation d) => dyadicIncrementRawVector j x (z i)) z - _
  rw [LiftL2.polynomialLift_centering_l2 (rowIncrementPolynomial_degree) hdegree]
  change _ = eval (dyadicIncrementRawMean θ j x) F + _ - _
  rw [rowIncrementPolynomial_eval, add_sub_cancel_left]
  simp only [LiftL2.centeredKernelExpansion, zero_add]
  apply Finset.sum_congr rfl
  intro r _
  unfold LiftL2.kernelStatistic LiftL2.kernelSum
  apply congrArg (fun a => (((r.val + 1).factorial : ℝ) *
    (n.descFactorial (r.val + 1) : ℝ))⁻¹ * a)
  apply Finset.sum_congr rfl
  intro e _
  rw [hF]
  simp [dyadicIncrementKernel, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_sub, incrementPilotCoordinate_mean θ hθ]
end

section
/-! Fixed-level uniform coefficient bounds used only for spatial integrability.
The sharp moment budget is supplied separately by the actual pilot moments. -/

open MvPolynomial

variable {d ℓ : ℕ} (j : ℕ)

/-- A finite continuous scalar family has one positive bound on the cube. -/
theorem finiteContinuousFamily_uniform_cube_bound {ι : Type*} [Fintype ι]
    (f : Covariate d → ι → ℝ) (hf : ∀ i, Continuous (fun x => f x i)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ unitCube d, ∀ i, |f x i| ≤ M := by
  obtain ⟨M, hM⟩ := (unitCube_isCompact d).bddAbove_image (continuous_pi hf).norm.continuousOn
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx i
  have hi : |f x i| ≤ ‖f x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f x) i
  exact hi.trans ((hM (mem_image_of_mem _ hx)).trans (le_max_right _ _))

theorem dyadicPilotPolynomial_coeff_continuous
    (a : LocalPilotIndex d ℓ) {e : Fin d →₀ ℕ} :
    Continuous (fun x : Covariate d => (dyadicPilotPolynomial j x a).coeff e) := by
  cases a with
  | inl a =>
    exact polynomialCoefficientContinuous_mul (dyadicFeaturePolynomial_coeff_continuous)
      (dyadicFeaturePolynomial_coeff_continuous) e
  | inr a => cases a <;> exact dyadicFeaturePolynomial_coeff_continuous e

end

section
/-! Actual measurable finite coordinate fields and fixed-level bounds.
These bounds establish Bochner integrability; sharp level dependence is obtained
from the separate original-law pilot energy estimates. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {q d ℓ : ℕ} (j : ℕ) (a : LocalPilotIndex d ℓ)

theorem dyadicPilotCoordinate_measurable :
    Measurable (fun x : Covariate d => dyadicPilotCoordinate j x a) := by
  apply (measurable_const : Measurable (fun _ : Covariate d => dyadicPilotScale d j)).smul
  unfold pilotPolynomialLinear
  apply Finset.measurable_sum
  intro β _
  exact (dyadicPilotPolynomial_coeff_continuous j a).measurable.smul
    ((measurable_of_countable (fun c : Fin (Fintype.card (DyadicPilotLabelIndex d j)) =>
      (ContinuousLinearMap.proj ((Fintype.equivFin
        (PilotBasisIndex (Fintype.card (DyadicPilotLabelIndex d j)) d (2 * ℓ)))
          ((c, β), dyadicPilotResponse a)) :
        (Fin (DyadicGlobalDimension d ℓ j) → ℝ) →L[ℝ] ℝ))).comp (dyadicPilotLabel_measurable j))

theorem preconditionedPilotCoordinate_measurable :
    Measurable (fun x : Covariate d => preconditionedPilotCoordinate j x a) := by
  unfold preconditionedPilotCoordinate
  exact Finset.measurable_sum Finset.univ (fun β _ =>
    ((dyadicKnownGram_inverse_measurable j).eval_matrix (i := localPilotRow a) (j := β)).smul
      (dyadicPilotCoordinate_measurable j (localPilotReplaceRow a β)))

theorem incrementPilotFreeCoordinate_measurable
    {a : incrementVariables (anchoredDimension d ℓ)} :
    Measurable (fun x : Covariate d => incrementPilotFreeCoordinate j x a) := by
  have hc (a : LocalPilotIndex d ℓ) :=
    (ContinuousLinearMap.precomp ℝ (incrementGlobalCurrent j)).measurable.comp
      (preconditionedPilotCoordinate_measurable j a)
  have hp (a : LocalPilotIndex d ℓ) :=
    (ContinuousLinearMap.precomp ℝ (incrementGlobalParent j)).measurable.comp
      (preconditionedPilotCoordinate_measurable (j - 1) a)
  cases a with
  | inl a =>
    cases a with
    | inl a => exact hc _
    | inr a =>
      change Measurable (fun x : Covariate d => if j = 0 then
        (if a.2.1 = a.2.2 then incrementGlobalOne j else 0) else _)
      split_ifs
      · exact measurable_const
      · exact measurable_const
      · exact hp (Sum.inl (anchoredFinIndex a.2.1, anchoredFinIndex a.2.2))
  | inr a =>
    rcases a with ⟨parent, response, i⟩
    simp only [incrementPilotFreeCoordinate]
    split_ifs
    · exact measurable_const
    · exact hp (Sum.inr (Sum.inr (anchoredFinIndex i)))
    · exact hp (Sum.inr (Sum.inl (anchoredFinIndex i)))
    · exact hc (Sum.inr (Sum.inr (anchoredFinIndex i)))
    · exact hc (Sum.inr (Sum.inl (anchoredFinIndex i)))

theorem real_pi_projection_norm_le {ι : Type*} [Fintype ι] {i : ι} :
    ‖(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v i

theorem pilotPolynomialLinear_norm_le {c : Fin q}
    {P : MvPolynomial (Fin d) ℝ} {response : Bool} {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ β : PolynomialBox d ℓ, |P.coeff (polynomialBoxExponent β)| ≤ M) :
    ‖pilotPolynomialLinear (ℓ := ℓ) c P response‖ ≤
      (Fintype.card (PolynomialBox d ℓ) : ℝ) * M := by
  apply (norm_sum_le _ _).trans
  trans ∑ _β : PolynomialBox d ℓ, M
  · apply Finset.sum_le_sum
    intro β _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hP β) (real_pi_projection_norm_le) (norm_nonneg _) hM).trans_eq (mul_one M)
  simp

theorem dyadicPilotCoordinate_uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ unitCube d, ∀ a : LocalPilotIndex d ℓ,
      ‖dyadicPilotCoordinate j x a‖ ≤ M := by
  obtain ⟨P, hP, hcap⟩ :
      ∃ M : ℝ, 0 < M ∧ ∀ x ∈ unitCube d, ∀ a : LocalPilotIndex d ℓ,
        ∀ β : PolynomialBox d (2 * ℓ),
          |(dyadicPilotPolynomial j x a).coeff (polynomialBoxExponent β)| ≤ M := by
    obtain ⟨M, hM, hb⟩ := finiteContinuousFamily_uniform_cube_bound
      (fun x (i : LocalPilotIndex d ℓ × PolynomialBox d (2 * ℓ)) =>
        (dyadicPilotPolynomial j x i.1).coeff (polynomialBoxExponent i.2))
      (fun i => dyadicPilotPolynomial_coeff_continuous j i.1)
    exact ⟨M, hM, fun x hx a β => hb x hx (a, β)⟩
  refine ⟨max 1 (dyadicPilotScale d j * ((Fintype.card (PolynomialBox d (2 * ℓ)) : ℝ) * P)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx a
  have hscale : 0 ≤ dyadicPilotScale d j := by dsimp [dyadicPilotScale]; positivity
  rw [dyadicPilotCoordinate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
  exact (mul_le_mul_of_nonneg_left (pilotPolynomialLinear_norm_le hP.le
    (hcap x hx a)) hscale).trans (le_max_right _ _)

theorem preconditionedPilotCoordinate_uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ unitCube d, ∀ a : LocalPilotIndex d ℓ,
      ‖preconditionedPilotCoordinate j x a‖ ≤ M := by
  obtain ⟨L, hL, hLb⟩ := dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ)
  obtain ⟨P, hP, hPb⟩ := dyadicPilotCoordinate_uniform_bound (d := d) (ℓ := ℓ) j
  let B := (Fintype.card (AnchoredIndex d ℓ) : ℝ) * (L * P)
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx a
  letI : Nonempty (AnchoredIndex d ℓ) := ⟨localPilotRow a⟩
  unfold preconditionedPilotCoordinate
  apply (norm_sum_le _ _).trans
  trans ∑ _β : AnchoredIndex d ℓ, L * P
  · apply Finset.sum_le_sum
    intro β _
    rw [norm_smul]
    exact mul_le_mul ((matrix_real_entry_norm_le _ _ _).trans (hLb j x hx))
      (hPb x hx _) (norm_nonneg _) hL.le
  trans B
  · simp [B]
  exact le_max_right _ _

theorem incrementPilotCoordinate_uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ unitCube d, ‖incrementPilotCoordinate (ℓ := ℓ) j x‖ ≤ M := by
  obtain ⟨C, hC, hCb⟩ := preconditionedPilotCoordinate_uniform_bound (d := d) (ℓ := ℓ) j
  obtain ⟨P, hP, hPb⟩ := preconditionedPilotCoordinate_uniform_bound (d := d) (ℓ := ℓ) (j - 1)
  let M := max 1 (max C P)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro x hx
  have hCM : C ≤ M := (le_max_left C P).trans (le_max_right 1 (max C P))
  have hPM : P ≤ M := (le_max_right C P).trans (le_max_right 1 (max C P))
  have hc (a : LocalPilotIndex d ℓ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hCb x hx a) (show ‖incrementGlobalCurrent (d := d) (ℓ := ℓ) j‖ ≤ 1 from ContinuousLinearMap.norm_pi_le_of_le
  (fun _ => real_pi_projection_norm_le) zero_le_one) (norm_nonneg _) hC.le).trans
        (by simpa only [mul_one] using hCM))
  have hp (a : LocalPilotIndex d ℓ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hPb x hx a) (show ‖incrementGlobalParent (d := d) (ℓ := ℓ) j‖ ≤ 1 from ContinuousLinearMap.norm_pi_le_of_le
  (fun _ => real_pi_projection_norm_le) zero_le_one) (norm_nonneg _) hP.le).trans
        (by simpa only [mul_one] using hPM))
  apply ContinuousLinearMap.norm_pi_le_of_le _ hM.le
  intro i
  let a := (Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm i
  change ‖incrementPilotFreeCoordinate j x a‖ ≤ M
  cases a with
  | inl a =>
    cases a with
    | inl a => exact hc _
    | inr a =>
      simp only [incrementPilotFreeCoordinate]
      split_ifs
      · exact (real_pi_projection_norm_le).trans (le_max_left _ _)
      · simpa only [norm_zero] using hM.le
      simp [*]
  | inr a =>
    rcases a with ⟨parent, response, i⟩
    simp only [incrementPilotFreeCoordinate]
    split_ifs
    · simpa only [norm_zero] using hM.le
    · exact hp (Sum.inr (Sum.inr (anchoredFinIndex i)))
    · exact hp (Sum.inr (Sum.inl (anchoredFinIndex i)))
    · exact hc (Sum.inr (Sum.inr (anchoredFinIndex i)))
    simp [*]
end

section
/-! Joint Borel derivative coefficient fields for actual dyadic pilots. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

instance finiteInputMultilinearMeasurableSpace {p k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    MeasurableSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) F) := borel _

instance finiteInputMultilinearBorelSpace {p k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    BorelSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) F) := ⟨rfl⟩

instance finiteInputScalarMultilinearFiniteDimensional (p k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ) := by
  let e : (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ) →L[ℝ]
      ((Fin k → Fin p) → ℝ) := ContinuousLinearMap.pi (fun σ =>
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin p → ℝ) ℝ
      (fun i => Pi.single (σ i) 1))
  apply FiniteDimensional.of_injective e.toLinearMap
  intro H G he
  ext v
  change H.toMultilinearMap v = G.toMultilinearMap v
  rw [LiftL2.multilinear_coordinate_expansion H.toMultilinearMap,
    LiftL2.multilinear_coordinate_expansion G.toMultilinearMap]
  apply Finset.sum_congr rfl
  intro σ _
  have hc := congrFun he σ
  change H (fun i => Pi.single (σ i) 1) = G (fun i => Pi.single (σ i) 1) at hc
  exact congrArg (fun a => a * ∏ i, v i (σ i)) hc

section
variable {p q r k : ℕ}

theorem rowFunctional_continuous : Continuous (rowFunctional (r := r)) := by
  unfold rowFunctional
  fun_prop

theorem continuous_row_postcompose :
    Continuous (fun z : (Fin r → ℝ) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) (Fin r → ℝ) =>
        (rowFunctional z.1).compContinuousMultilinearMap z.2) := by
  change Continuous (fun z : (Fin r → ℝ) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) (Fin r → ℝ) =>
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Fin p → ℝ)
      (Fin r → ℝ) ℝ (rowFunctional z.1)) z.2)
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Fin p → ℝ)
    (Fin r → ℝ) ℝ).continuous.comp (rowFunctional_continuous.comp continuous_fst)).clm_apply continuous_snd

theorem continuous_multilinear_pullback :
    Continuous (fun z :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ ×
        ((Fin q → ℝ) →L[ℝ] (Fin p → ℝ)) =>
        z.1.compContinuousLinearMap (fun _ => z.2)) := by
  change Continuous (fun z :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ ×
        ((Fin q → ℝ) →L[ℝ] (Fin p → ℝ)) =>
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin k => Fin q → ℝ) (fun _ : Fin k => Fin p → ℝ) ℝ (fun _ => z.2)) z.1)
  fun_prop

end

variable {d : ℕ} (C : ModelConstants d) [Nonempty (AnchoredIndex d C.order)]
  (θ : RegressionParameter d) (hθ : Admissible C θ) (j : ℕ) (y : ℝ)
  (hy : |y| ≤ C.holderBound) (m k : ℕ)
  (row : Covariate d × Covariate d → Fin (anchoredDimension d C.order) → ℝ)
  (hrowMeas : Measurable row) (M : Measure (Covariate d × Covariate d))
include hθ

/-- The anchor and arbitrary measurable physical row determine a Borel
global derivative field under the original admissible population law. -/
theorem dyadicIncrementKernel_field_measurable
    (hrow : Measurable row) :
    Measurable (fun w : Covariate d × Covariate d =>
      dyadicIncrementKernel C θ j w.1 y m (row w) k) := by
  have hm : Measurable (fun w : Covariate d × Covariate d =>
      dyadicIncrementRawMean (ℓ := C.order) θ j w.1) :=
    (dyadicIncrementRawMean_measurable (ℓ := C.order) hθ j).comp measurable_fst
  have hscalar := continuous_row_postcompose.measurable.comp (hrow.prodMk
    (((incrementFinVector_contDiff (anchoredDimension d C.order)
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m).continuous_iteratedFDeriv
        (show (k : WithTop ℕ∞) ≤ ⊤ from le_top)).measurable.comp hm))
  change Measurable (fun w : Covariate d × Covariate d =>
    (rowFunctional (row w)).compContinuousMultilinearMap
      (iteratedFDeriv ℝ k (incrementFinVector (anchoredDimension d C.order)
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m)
        (dyadicIncrementRawMean θ j w.1))) at hscalar
  have heq : (fun w : Covariate d × Covariate d =>
      (rowFunctional (row w)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (incrementFinVector (anchoredDimension d C.order)
          C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m)
          (dyadicIncrementRawMean θ j w.1))) =
      (fun w => iteratedFDeriv ℝ k (incrementFinScalar
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m (row w))
        (dyadicIncrementRawMean θ j w.1)) := by
    funext w
    ext v
    exact (incrementFinScalar_iteratedFDeriv).symm
  rw [heq] at hscalar
  exact continuous_multilinear_pullback.measurable.comp
    (hscalar.prodMk (((ContinuousLinearMap.piEquivL ℝ
      (Fin (Fintype.card (IncrementGlobalIndex d C.order j)) → ℝ)
      (fun _ : Fin (Fintype.card (incrementVariables (anchoredDimension d C.order))) =>
        ℝ)).continuous.measurable.comp
        (measurable_pi_iff.mpr (fun _ => incrementPilotFreeCoordinate_measurable j))).comp measurable_fst))

include hy

/-- A finite level has a genuine bounded coefficient field on every
bounded-row, cube-supported parameter measure. This cap is used only to
justify Bochner integration; the sharper raw-energy estimate is separate. -/
theorem dyadicIncrementKernel_field_norm_bound
    (R : ℝ) (hR : 0 ≤ R)
    (hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d)
    (hrow : ∀ᵐ w ∂M, (∑ i, |row w i|) ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ w ∂M, ‖dyadicIncrementKernel C θ j w.1 y m (row w) k‖ ≤ B := by
  obtain ⟨D, A, hD, hA, hder⟩ := admissible_dyadic_increment_all_derivative_bound C
  obtain ⟨L, hL, hmap⟩ := incrementPilotCoordinate_uniform_bound (d := d) (ℓ := C.order) j
  refine ⟨max 1 (R * D * (k.factorial : ℝ) * A ^ k * L ^ k), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hcube, hrow] with w hw hr
  apply le_trans _ (le_max_right _ _)
  unfold dyadicIncrementKernel
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hlprod : (∏ _i : Fin k, ‖incrementPilotCoordinate (ℓ := C.order) j w.1‖) ≤ L ^ k := (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hmap _ hw)).trans_eq (by simp)
  refine mul_le_mul ?_ hlprod (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (by positivity)
  apply (hder θ hθ j w.1 hw y hy m k (row w)).trans
  gcongr

include hrowMeas

theorem dyadicIncrementKernel_weighted_integrable
    [IsFiniteMeasure M]
    {R : ℝ} (hR : 0 ≤ R) (hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d)
    (hrow : ∀ᵐ w ∂M, (∑ i, |row w i|) ≤ R) (ν : Covariate d × Covariate d → ℝ)
    (hν : MemLp ν 2 M) :
    Integrable (fun w => ν w • dyadicIncrementKernel C θ j w.1 y m (row w) k) M := by
  obtain ⟨B, _, hcap⟩ := dyadicIncrementKernel_field_norm_bound C θ hθ j y hy m k row M R hR hcube hrow
  exact (hν.integrable (by norm_num)).smul_bdd B
    (dyadicIncrementKernel_field_measurable C θ hθ j y m k row hrowMeas).aestronglyMeasurable hcap
end

end NearlyMinimax
