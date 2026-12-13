module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.LocalizedKrylov
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.Assembly

/-! # Interior smoothing and boundary correction for the Krylov estimate -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.LsuFree

open Parabolic Parabolic.KrylovEstimate
open Set Filter MeasureTheory
open scoped Topology MatrixOrder Matrix.Norms.Elementwise

/-- Interior smoothing controls the residual norm and corrects the boundary. -/
theorem exists_smooth_subsolution_close_direct
    N (hN : 1 ≤ N) (lam : ℝ) (_hlam : 0 < lam)
    t₀ h v₀ (hh : 0 < h)
    a f u
    (ha : ContinuousOn a (krylovClosedCylinder t₀ h v₀))
    (hlo : ∀ z ∈ krylovClosedCylinder t₀ h v₀,
      lam • 1 ≤ a z)
    (hf : MemLp f (parabolicExponent N)
      (volume.restrict (krylovCylinder t₀ h v₀)))
    (hu : IsScalarC12On u (krylovCylinder t₀ h v₀))
    (huc : ContinuousOn u (krylovClosedCylinder t₀ h v₀))
    (hsub : ∀ᵐ z ∂volume.restrict (krylovCylinder t₀ h v₀), residual a u z ≤ f z)
    (hb : ∀ z ∈ krylovParabolicBoundary t₀ h v₀, u z ≤ 0)
    {ε} (hε : 0 < ε) :
    ∃ (A : CoefficientField N) (F w : TimeVelocity N → ℝ),
      IsContinuousCoefficient A ∧ Continuous F ∧ ContDiff ℝ 2 w ∧
      (∀ z ∈ closedParabolicCylinder h 0,
        lam • 1 ≤ coefficientAt A z) ∧
      IsParabolicSubsolutionOn A F w (parabolicInterior h 0) ∧
      (∀ z ∈ forwardParabolicBoundary h 0, w z ≤ 0) ∧
      (∀ z ∈ closedParabolicCylinder h 0,
        |w z - u (innerMap t₀ h v₀ 1 z)| ≤ ε) ∧
      parabolicLpNormOn N (fun z => max (F z) 0)
          (parabolicInterior h 0) ≤
        parabolicLpNormOn N f (krylovCylinder t₀ h v₀) + ε := by
  let Q := krylovCylinder t₀ h v₀
  let K := krylovClosedCylinder t₀ h v₀
  let S := parabolicInterior h (0 : PDE.Vec N)
  let L := closedParabolicCylinder h (0 : PDE.Vec N)
  have hQ := isOpen_krylovCylinder t₀ h v₀
  have hQK : Q ⊆ K := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩,
      PDE.euclideanBall_subset_euclideanClosedBall v₀ 1 hz.2⟩
  have hL : IsCompact L := isCompact_closedParabolicCylinder h 0
  have hSL : S ⊆ L := parabolicInterior_subset_closedParabolicCylinder h 0
  obtain ⟨hgp, hgnorm⟩ := positive_residual_memLp_norm_le hQ.measurableSet a u f
    ((continuousOn_residual a u (ha.mono hQK) hu).aestronglyMeasurable hQ.measurableSet) hf hsub
  let gp := fun z => max (residual a u z) 0
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨ρ, hρ, hρ1, hvalue⟩ :=
    exists_innerMap_value_close t₀ h v₀ hh u huc hη
  let Φ := innerMap t₀ h v₀ ρ
  let q := u ∘ Φ
  let ar := a ∘ Φ
  have hΦ : Continuous Φ := (contDiff_parabolicAffine _ _ _).continuous
  have hLV := innerMap_mapsTo t₀ h v₀ hh hρ hρ1
  have hVK : MapsTo Φ (Φ ⁻¹' Q) K := fun z hz => hQK hz
  obtain ⟨hq, hjet⟩ := scalarC12On_affine_pullback hQ u hu
    (t₀ - h + (1 - ρ ^ 2) * h / 2) v₀ hρ
  have har := ha.comp hΦ.continuousOn (fun z hz => hVK (hLV hz))
  obtain ⟨ae, hae, he⟩ := exists_continuous_matrix_extension hL.isClosed ar har
  let total := fun z => ∑ i, ∑ j, |ar z i j|
  have htotal : ContinuousOn total L := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn har)).abs
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn htotal
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound z hz : total z ≤ M :=
    (le_abs_self _).trans ((hM₀ z hz).trans (le_max_left _ _))
  let k := parabolicLpNormOn N (fun _ => 1) S
  obtain ⟨δ, hδ, hδη, hδnorm⟩ := HypoellipticAleksandrov.Parabolic.KrylovEstimate.small_tolerance hη (add_nonneg zero_le_one hM) ENNReal.toReal_nonneg
  obtain ⟨w₀, hw₀, hwjet⟩ := exists_smooth_scalar_jet_close (hQ.preimage hΦ) hL hLV q hq hδ
  let w := fun z => w₀ z + -2 * η
  let F := residual ae w₀
  let G := fun z => ρ ^ 2 * gp (Φ z)
  have hG := compressed_source_memLp_norm_le hN t₀ h v₀ hh hρ hρ1 gp hgp
  have hG0 z : 0 ≤ G z :=
    mul_nonneg (sq_nonneg ρ) (le_max_right _ _)
  have hres z (hz : z ∈ L) :
      residual ar q z = ρ ^ 2 * residual a u (Φ z) := by
    obtain ⟨ht, hs⟩ := hjet z (hLV hz)
    change scalarTimeDerivative q z = ρ ^ 2 * scalarTimeDerivative u (Φ z) at ht
    change scalarSpatialHessian q z = ρ ^ 2 • scalarSpatialHessian u (Φ z) at hs
    unfold KrylovEstimate.residual
    rw [ht, hs, matrixContraction_smul_right]
    change _ - ρ ^ 2 * matrixContraction (a (Φ z)) _ = _
    ring
  have hFbound z (hz : z ∈ S) : F z ≤ G z + δ * (1 + M) := by
    have hzL := hSL hz
    have hab := residual_difference_le (ar z) q w₀ z hδ.le (hbound z hzL)
      (hwjet z hzL).2.1 (hwjet z hzL).2.2.2
    have heq : residual ae w₀ z = residual (fun _ => ar z) w₀ z := by
      unfold KrylovEstimate.residual
      rw [he hzL]
    have heq' : residual (fun _ => ar z) q z = residual ar q z := rfl
    rw [← heq, heq', hres z hzL] at hab
    have hpos : ρ ^ 2 * residual a u (Φ z) ≤ G z :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg ρ)
    have hab' := (le_abs_self _).trans hab
    linarith
  have hFnorm := positive_norm_le_add_constant (measurableSet_parabolicInterior h 0)
    ((measure_mono hSL).trans_lt hL.measure_lt_top) F G
    (continuous_residual ae w₀ hae hw₀).aestronglyMeasurable hG.1
    (fun z _ => hG0 z) (mul_nonneg hδ.le (add_nonneg zero_le_one hM)) hFbound
  refine ⟨fun t v => ae (t, v), F, w, hae, continuous_residual ae w₀ hae hw₀, hw₀.add contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change _ ≤ ae z
    rw [he hz]
    exact hlo (Φ z) (hVK (hLV hz))
  · intro z _
    rw [parabolicOperator_add_const]
    exact le_of_eq (scalar_residual_eq_parabolicOperator ae w₀ hw₀ z).symm
  · intro z hz
    have hzL : z ∈ L := by
      rcases hz with hz | hz
      · exact ⟨⟨by rw [hz.1], by rw [hz.1]; exact hh.le⟩, hz.2⟩
      · exact ⟨hz.1, hz.2.le⟩
    have hbu := hb _ (innerMap_one_boundary t₀ h v₀ hz)
    have hupper := (le_abs_self _).trans
      ((abs_sub_le _ _ _).trans (add_le_add (hwjet z hzL).1 (hvalue z hzL)))
    linarith
  · intro z hz
    have heq : w z - u (innerMap t₀ h v₀ 1 z) =
        w₀ z - u (innerMap t₀ h v₀ 1 z) + -2 * η := by ring
    rw [heq]
    have hneg : |(-2) * η| = 2 * η := by
      rw [abs_mul, abs_of_pos hη]; norm_num
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_sub_le _ _ _).trans (add_le_add (hwjet z hz).1 (hvalue z hz))) le_rfl).trans (by
      rw [hneg]
      dsimp [η] at *
      linarith))
  · exact hFnorm.trans ((add_le_add (hG.2.trans hgnorm) hδnorm).trans (add_le_add le_rfl (by change ε / 4 ≤ ε; linarith)))

/-! # The scalar parabolic Aleksandrov estimate on the Krylov cylinders -/

/-- Krylov's scalar parabolic Aleksandrov estimate, uniformly over location and height. -/
theorem parabolic_aleksandrov_direct
    N (hN : 1 ≤ N) (lam Lam : ℝ) (hlam : 0 < lam) (_hLam : lam ≤ Lam) :
    ∃ C, 0 ≤ C ∧
      ∀ t₀ v₀ h, 0 < h → h ≤ 1 →
      ∀ a f u,
        ContinuousOn a (krylovClosedCylinder t₀ h v₀) →
        (∀ z ∈ krylovClosedCylinder t₀ h v₀, (a z).IsSymm) →
        (∀ z ∈ krylovClosedCylinder t₀ h v₀,
          lam • 1 ≤ a z ∧ a z ≤ Lam • 1) →
        MemLp f (parabolicExponent N) (volume.restrict (krylovCylinder t₀ h v₀)) →
        IsScalarC12On u (krylovCylinder t₀ h v₀) →
        ContinuousOn u (krylovClosedCylinder t₀ h v₀) →
        (∀ᵐ z ∂volume.restrict (krylovCylinder t₀ h v₀),
          scalarTimeDerivative u z - matrixContraction (a z) (scalarSpatialHessian u z)
            ≤ f z) →
        (∀ z ∈ krylovParabolicBoundary t₀ h v₀, u z ≤ 0) →
        ∀ z ∈ krylovCylinder t₀ h v₀,
          u z ≤ C * parabolicLpNormOn N f (krylovCylinder t₀ h v₀) := by
  obtain ⟨C, hC, hABP⟩ := parabolic_abp_unit_of_lower_ellipticity N hN lam hlam
  refine ⟨C, hC.le, ?_⟩
  intro t₀ v₀ h hh hh1 a f u ha _hsym hell hf hu huc hsub hb z hz
  let Z := (z.1 - (t₀ - h), z.2 - v₀)
  have hZ : Z ∈ closedParabolicCylinder h 0 := by
    refine ⟨⟨by linarith [hz.1.1],
      by linarith [hz.1.2]⟩, ?_⟩
    change _ ≤ 1 ^ 2
    simpa [PDE.euclideanSqDist, Pi.sub_apply, sub_zero] using
      (show PDE.euclideanSqDist z.2 v₀ < 1 ^ 2 from hz.2).le
  have hmap : KrylovEstimate.innerMap t₀ h v₀ 1 Z = z := by
    apply Prod.ext
    · simp only [KrylovEstimate.innerMap, parabolicAffine, Z, one_pow,
        sub_self, zero_mul, zero_div, add_zero, one_mul]
      ring
    · simp only [KrylovEstimate.innerMap, parabolicAffine, Z, one_smul]
      simp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨A, F, w, hA, hF, hw, hlo, hsw, hbw, hclose, hnorm⟩ :=
    exists_smooth_subsolution_close_direct N hN lam hlam t₀ h v₀ hh a f u
      ha (fun y hy => (hell y hy).1) hf hu huc hsub hb hδ
  have hestimate := hABP hh hh1 0 A F w hA hF hw hlo hsw hbw Z hZ
  have hvalue := hclose Z hZ
  rw [hmap] at hvalue
  have hupper := (neg_le_abs (w Z - u z)).trans hvalue
  have herror : δ * (C + 1) = ε := div_mul_cancel₀ ε (by linarith)
  nlinarith

end HypoellipticAleksandrov.KineticAleksandrov.LsuFree

/-!
# Localized source estimate for the companion paper, Proposition 4.2

Admissibility of the radius and the localized bound for the companion paper, Proposition 4.2.

Setting: `0 ≤ F ∈ C_c^∞((0,1) × ℝ^d)`, smooth symmetric `B` with `λ ≤ B ≤ Λ`, `α ∈ [0,1)`,
`v_*`, `R > 0` with `R² = max {1, 4 d Λ}`, and `V` a classical solution of
`∂_r V + B : D_v² V = -F` on `(α, 1) × B_R(v_*)` with zero terminal and lateral values.

* `localizedKrylov_admissible` (admissibility): the reflected and rescaled
  `u(t, y) = V(1 - R² t, v_* + R y)` on `Q = (0, h) × B_1(0)`, `h = (1 - α)/R²`, together with
  `a(t, y) = B(1 - R² t, v_* + R y)` and `f = R² F(1 - R² t, v_* + R y)`, satisfies every
  hypothesis of the interior estimate `parabolic_aleksandrov_direct`.
* `localizedBound` (the bound): `0 ≤ V ≤ C R^(d/(d+1)) ‖F‖_{L^{d+1}}` on the closed cylinder with
  `C` depending only on `d, λ, Λ`.

Interior regularity and value continuity replace derivative boundary extensions.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set Filter
open scoped Topology MatrixOrder Matrix.Norms.Elementwise ENNReal

variable {d : ℕ}

section Admissibility

variable {lam Lam : ℝ} {B : CoefficientField d}
  {F : TimeVelocity d → ℝ} {α R : ℝ} {vStar : PDE.Vec d} {V : TimeVelocity d → ℝ}
  (hd : 0 < d) (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (hsymm : ∀ r v, (B r v).IsSymm) (hsmooth : IsSmoothCoefficient B)
  (hlow : ∀ r v, lam • (1 : PDE.Mat d) ≤ B r v) (hup : ∀ r v, B r v ≤ Lam • (1 : PDE.Mat d))
  (hF0 : ∀ z, 0 ≤ F z) (hFs : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
  (hFsupp : tsupport F ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)
  (hα0 : 0 ≤ α) (hα1 : α < 1) (hR : 0 < R) (hR1 : 1 ≤ R)
  (hV : IsClassicalBackwardDirichletSolution α 1 (PDE.euclideanBall vStar R) B
    (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v)) (fun _ => 0) (fun _ => 0) V)

include hd hlam hLam hsymm hsmooth hlow hup hF0 hFs hFc hFsupp hα0 hα1 hR hR1 hV

omit hd hLam hFsupp in
/-- Admissibility of the reflected and rescaled localized solution (for any `R ≥ 1`). -/
theorem localizedKrylov_admissible_of_one_le_direct :
    IsScalarC12On (localizedScaled R vStar V)
        (krylovCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d)) ∧
      ContinuousOn (localizedScaled R vStar V)
        (krylovClosedCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d)) ∧
      ContinuousOn (localizedCoefficient R vStar B)
        (krylovClosedCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d)) ∧
      (∀ z ∈ krylovClosedCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d),
        (localizedCoefficient R vStar B z).IsSymm) ∧
      (∀ z ∈ krylovClosedCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d),
        lam • (1 : PDE.Mat d) ≤ localizedCoefficient R vStar B z ∧
          localizedCoefficient R vStar B z ≤ Lam • (1 : PDE.Mat d)) ∧
      0 < localHeight α R ∧ localHeight α R ≤ 1 ∧
      MemLp (localizedSource R vStar F) (parabolicExponent d)
        (volume.restrict
          (krylovCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d))) ∧
      (∀ z ∈ krylovCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d),
        scalarTimeDerivative (localizedScaled R vStar V) z -
            matrixContraction (localizedCoefficient R vStar B z)
              (scalarSpatialHessian (localizedScaled R vStar V) z) =
          localizedSource R vStar F z) ∧
      (∀ z, 0 ≤ localizedSource R vStar F z) ∧
      (∀ z ∈ krylovParabolicBoundary (localHeight α R) (localHeight α R) (0 : PDE.Vec d),
        localizedScaled R vStar V z = 0) ∧
      parabolicLpNormOn d (localizedSource R vStar F)
          (krylovCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d)) =
        R ^ ((d : ℝ) / ((d : ℝ) + 1)) *
          parabolicLpNormOn d F
            (scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R)) ∧
      (∀ z ∈ scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R), 0 ≤ V z) := by
  have hQV : IsOpen (scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R)) :=
    isOpen_Ioo.prod (PDE.isOpen_euclideanBall vStar R)
  have hQ : krylovCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d) ⊆
      reflectScale R vStar ⁻¹'
        scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R) :=
    fun z hz => (mem_krylovCylinder_iff_reflectScale hR z).1 hz
  have hFcont : Continuous F := hFs.continuous
  have hKsub := krylovClosedCylinder_subset_preimage (α := α) (vStar := vStar) (d := d) hR
  refine ⟨?_, ?_, ?_, ?_, ?_,
    localHeight_pos hα1 hR, localHeight_le_one hα0 hR1, ?_, ?_, ?_, ?_, ?_,
    classical_solution_nonneg hlam hF0 hα1 hR hsmooth hlow hV⟩
  · have hc := (isScalarC12On_reflectScale hQV hV.2.1 hR vStar).1
    exact ⟨hc.continuousOn.mono hQ,
      fun z hz => hc.timeSlice_differentiableAt (hQ hz),
      fun z hz => hc.spatialSlice_contDiffAt (hQ hz),
      hc.continuousOn_scalarTimeDerivative.mono hQ,
      hc.continuousOn_scalarSpatialGradient.mono hQ,
      hc.continuousOn_scalarSpatialHessian.mono hQ⟩
  · exact hV.1.comp (continuous_reflectScale R vStar).continuousOn hKsub
  · exact (hsmooth.continuous.comp (continuous_reflectScale R vStar)).continuousOn
  · intro z _
    exact hsymm _ _
  · intro z _
    exact ⟨hlow _ _, hup _ _⟩
  · exact memLp_localizedSource hR hFcont (hFcont.memLp_of_hasCompactSupport hFc)
  · intro z hz
    have hz' := hQ hz
    show scalarTimeDerivative (fun w => V (reflectScale R vStar w)) z -
        matrixContraction (coefficientAt B (reflectScale R vStar z))
          (scalarSpatialHessian (fun w => V (reflectScale R vStar w)) z) =
        R ^ 2 * F (reflectScale R vStar z)
    rw [scaled_operator_eq hQV hV.2.1 hR vStar B hz']
    have hp := hV.2.2.1 _ hz'
    simp only [scalarParabolicZeroOrderOperator_apply] at hp
    have hv0 : PDE.vecDot (0 : PDE.Vec d)
        (scalarSpatialGradient V (reflectScale R vStar z)) = 0 := by
      simp [PDE.vecDot]
    have hsum : scalarTimeDerivative V (reflectScale R vStar z) +
        matrixContraction (coefficientAt B (reflectScale R vStar z))
          (scalarSpatialHessian V (reflectScale R vStar z)) =
        -F (reflectScale R vStar z) := by
      simpa [hv0, coefficientAt] using hp
    rw [hsum]
    ring
  · intro z
    exact mul_nonneg (sq_nonneg R) (hF0 _)
  · intro z hz
    have hmem := krylovParabolicBoundary_subset_preimage (α := α) (vStar := vStar) hR hz
    change reflectScale R vStar z ∈ scalarParabolicTerminalFace 1 (PDE.euclideanBall vStar R) ∪
      scalarParabolicLateralFace α 1 (PDE.euclideanBall vStar R) at hmem
    show V (reflectScale R vStar z) = 0
    generalize reflectScale R vStar z = w at hmem
    rcases w with ⟨r, y⟩
    rcases hmem with ht | hl
    · rw [mem_scalarParabolicTerminalFace_iff] at ht
      obtain ⟨rfl, hy⟩ := ht
      exact hV.2.2.2.1 y hy
    · exact hV.2.2.2.2 _ hl
  · exact parabolicLpNormOn_localizedSource hR hFcont

end Admissibility

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# The localized bound `0 ≤ V ≤ C R^(d/(d+1)) ‖F‖_{L^{d+1}}` (companion paper, Proposition 4.2)

The upper bound uses the interior Aleksandrov estimate applied to the reflected and rescaled
solution
of `LocalizedKrylov.lean`; the Jacobian of the scaling is `R^(d+2)`, giving the factor
`R^(d/(d+1))`.  The estimate holds on the whole closed cylinder: the open cylinder by Krylov,
the rest by continuity of `V`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set Filter
open scoped Topology MatrixOrder Matrix.Norms.Elementwise ENNReal

variable {d : ℕ}

/-- The localized bound with the `L^{d+1}` norm of `F` over the source cylinder itself. -/
theorem localizedBound_cylinder_direct
    (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C, 0 ≤ C ∧
      ∀ B (_ : ∀ r v, (B r v).IsSymm) (_ : IsSmoothCoefficient B)
        (_ : ∀ r v, lam • 1 ≤ B r v)
        (_ : ∀ r v, B r v ≤ Lam • 1)
        (F : TimeVelocity d → ℝ) (_ : ∀ z, 0 ≤ F z) (_ : ContDiff ℝ (⊤ : ℕ∞) F)
        (_ : HasCompactSupport F) (_ : tsupport F ⊆ Set.Ioo 0 1 ×ˢ Set.univ)
        α (_ : 0 ≤ α) (_ : α < 1) vStar R (_ : 0 < R)
        (_ : R ^ 2 = max 1 (4 * d * Lam))
        V
        (_ : IsClassicalBackwardDirichletSolution α 1 (PDE.euclideanBall vStar R) B
          (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v)) (fun _ => 0) (fun _ => 0) V),
        ∀ z ∈ scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R),
          0 ≤ V z ∧ V z ≤ C * R ^ (d / ((d : ℝ) + 1)) *
            parabolicLpNormOn d F
              (scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R)) := by
  obtain ⟨C, hC0, hK⟩ :=
    LsuFree.parabolic_aleksandrov_direct d hd lam Lam hlam hLam
  refine ⟨C, hC0, ?_⟩
  intro B hsymm hsmooth hlow hup F hF0 hFs hFc hFsupp α hα0 hα1 vStar R hR hRsq V hV
  obtain ⟨hInterior, hValue, hcoef, hsy, hbd, hpos, hle, hmem, hpde, -, hzero, hnorm, hnonneg⟩ := by
    refine localizedKrylov_admissible_of_one_le_direct hlam hsymm hsmooth hlow hup hF0 hFs hFc
      hα0 hα1 hR ?_ hV
    have h1 : 1 ≤ R ^ 2 := by rw [hRsq]; exact le_max_left _ _
    rcases lt_or_ge R 1 with h | h
    · nlinarith
    · exact h
  set Qk := krylovCylinder (localHeight α R) (localHeight α R) (0 : PDE.Vec d) with hQk
  set QV := scalarParabolicOpenCylinder α 1 (PDE.euclideanBall vStar R) with hQV
  set M : ℝ := C * R ^ (d / ((d : ℝ) + 1)) *
    parabolicLpNormOn d F QV with hM
  -- Krylov's estimate on the open cylinder
  have hqk := hK (localHeight α R) 0 (localHeight α R) hpos hle
    (localizedCoefficient R vStar B) (localizedSource R vStar F) (localizedScaled R vStar V)
    hcoef hsy hbd hmem hInterior hValue
    (ae_restrict_of_forall_mem (isOpen_krylovCylinder _ _ _).measurableSet
      (fun z hz => (hpde z hz).le))
    (fun z hz => (hzero z hz).le)
  have hclosure : closure QV = scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R) := by
    rw [hQV, scalarParabolicOpenCylinder, closure_prod_eq, closure_Ioo hα1.ne]
    rfl
  intro z hz
  refine ⟨hnonneg z hz, ?_⟩
  refine ContinuousWithinAt.closure_le (by rw [hclosure]; exact hz) ((hV.1 z hz).mono (subset_closure.trans hclosure.le)) continuousWithinAt_const ?_
  intro w hw
  obtain ⟨z, hz, rfl⟩ :
    ∃ z ∈ krylovCylinder (localHeight α R) (localHeight α R) 0,
    reflectScale R vStar z = w := by
    refine ⟨reflectScaleInv R vStar w, ?_, reflectScale_reflectScaleInv hR w⟩
    rw [mem_krylovCylinder_iff_reflectScale hR (vStar := vStar) (α := α),
      reflectScale_reflectScaleInv hR]
    exact hw
  have h1 := hqk z hz
  rw [hnorm] at h1
  change V (reflectScale R vStar z) ≤ _ at h1
  simpa [hM, mul_assoc] using h1

/-- Localized bound `0 ≤ V ≤ C R^(d/(d+1)) ‖F‖_{L^{d+1}}`, with the global `L^{d+1}` norm. -/
theorem localizedBound_direct
    (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C, 0 ≤ C ∧
      ∀ B (_ : ∀ r v, (B r v).IsSymm) (_ : IsSmoothCoefficient B)
        (_ : ∀ r v, lam • 1 ≤ B r v)
        (_ : ∀ r v, B r v ≤ Lam • 1)
        (F : TimeVelocity d → ℝ) (_ : ∀ z, 0 ≤ F z) (_ : ContDiff ℝ (⊤ : ℕ∞) F)
        (_ : HasCompactSupport F) (_ : tsupport F ⊆ Set.Ioo 0 1 ×ˢ Set.univ)
        α (_ : 0 ≤ α) (_ : α < 1) vStar R (_ : 0 < R)
        (_ : R ^ 2 = max 1 (4 * d * Lam))
        V
        (_ : IsClassicalBackwardDirichletSolution α 1 (PDE.euclideanBall vStar R) B
          (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v)) (fun _ => 0) (fun _ => 0) V),
        ∀ z ∈ scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R),
          0 ≤ V z ∧ V z ≤ C * R ^ (d / ((d : ℝ) + 1)) * parabolicLpNorm d F := by
  obtain ⟨C, hC0, hbound⟩ := localizedBound_cylinder_direct hd hlam hLam
  refine ⟨C, hC0, ?_⟩
  intro B hsymm hsmooth hlow hup F hF0 hFs hFc hFsupp α hα0 hα1 vStar R hR hRsq V hV z hz
  obtain ⟨h0, h1⟩ := hbound B hsymm hsmooth hlow hup F hF0 hFs hFc hFsupp α hα0 hα1 vStar R hR
    hRsq V hV z hz
  refine ⟨h0, h1.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono
        (hFs.continuous.memLp_of_hasCompactSupport (p := parabolicExponent d) (μ := volume) hFc).ne (eLpNorm_mono_measure F Measure.restrict_le_self))
    (mul_nonneg hC0 (Real.rpow_nonneg hR.le _))

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
