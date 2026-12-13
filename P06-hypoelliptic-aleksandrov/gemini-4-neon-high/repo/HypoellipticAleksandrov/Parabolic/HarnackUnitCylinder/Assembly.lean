module

public import HypoellipticAleksandrov.Parabolic.SourceLocalHarnackScaling
public import HypoellipticAleksandrov.Parabolic.HarnackUnitCylinder.ChainGeometry
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.ApproximationBounds

/-! # The classical parabolic Harnack inequality on the unit cylinder -/

@[expose] public section

noncomputable section

namespace HypoellipticAleksandrov.Parabolic
open PDE Real

open MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise

private theorem local_parabolic_harnack_classical
    {N : ℕ} (hN : 1 ≤ N) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ hBox : ℝ, 0 < hBox ∧ hBox ≤ 1 ∧
      ∀ (U : Set (TimeVelocity N)) (B : CoefficientField N)
        (u : TimeVelocity N → ℝ) (t0 : ℝ) (v0 : Vec N) (r : ℝ),
        IsOpen U → 0 < r →
        parabolicClosedBox 2 r (t0 - r ^ 2) v0 ⊆ U →
        IsContinuousCoefficientOn B U →
        HasLowerEllipticityOn lam B U → HasUpperEllipticityOn Lam B U →
        IsScalarC12On u U → IsNonnegativeOn u U →
        (∀ z ∈ U, scalarTimeDerivative u z =
          matrixContraction (coefficientAt B z) (scalarSpatialHessian u z)) →
        ∀ v ∈ velocityCube v0 (r / 2),
          hBox * u (t0, v0) ≤ u (t0 + r ^ 2, v) := by
  obtain ⟨hBox, C, hh0, hh1, hC, hsource⟩ :=
    exists_source_local_parabolic_harnack N hN lam hlam Lam hlamLam
  refine ⟨hBox, hh0, hh1, ?_⟩
  intro U B u t0 v0 r hU hr hKU hB hLower hUpper hu huNonneg heq v hv
  let K := parabolicClosedBox 2 r (t0 - r ^ 2) v0
  have hK : IsCompact K := isCompact_parabolicClosedBox _ _ _ _
  have hsourceMem : (t0, v0) ∈ K := by
    rw [mem_parabolicClosedBox_iff]
    exact ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r], fun i => by simpa using hr.le⟩
  have htargetMem : (t0 + r ^ 2, v) ∈ K := by
    rw [mem_parabolicClosedBox_iff]
    exact ⟨by nlinarith [sq_nonneg r], by nlinarith, fun i => (hv i).le.trans (by linarith)⟩
  have hBnorm_cont : ContinuousOn (fun z : TimeVelocity N => ∑ i : Fin N, ∑ j : Fin N, |coefficientAt B z i j|) K := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (continuous_abs.comp_continuousOn
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hB))).mono hKU
  obtain ⟨zM, _, hzM⟩ := hK.exists_isMaxOn ⟨(t0, v0), hsourceMem⟩ hBnorm_cont
  set M_B : ℝ := max 0 (∑ i : Fin N, ∑ j : Fin N, |coefficientAt B zM i j|)
  have hM_B_nn : 0 ≤ M_B := le_max_left _ _
  have hM_B_bd : ∀ z ∈ K, ∑ i : Fin N, ∑ j : Fin N, |coefficientAt B z i j| ≤ M_B := fun z hz =>
    (hzM hz).trans (le_max_right _ _)
  let Vconst : ℝ := parabolicLpNormOn N (fun _ : TimeVelocity N => (1 : ℝ)) K
  have hVconst_nn : 0 ≤ Vconst := ENNReal.toReal_nonneg
  let Kcoeff : ℝ := 2 + C * r ^ ((N : ℝ) / ((N : ℝ) + 1)) * ((1 + M_B) * Vconst)
  have hKcoeff_pos : 0 < Kcoeff := by positivity
  -- Prove hBox * u (t0, v0) ≤ u (t0 + r^2, v) + η for every η > 0
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / Kcoeff
  have hδ : 0 < δ := div_pos hη hKcoeff_pos
  obtain ⟨w, hw_cd, hw_close⟩ :=
    KrylovEstimate.exists_smooth_scalar_jet_close hU hK hKU u hu hδ
  let q : TimeVelocity N → ℝ := fun z => w z + δ
  have hq_cd : ContDiff ℝ 2 q := hw_cd.add contDiff_const
  have hq_nonneg : IsNonnegativeOn q K := fun z hz => by
    have hu0 := huNonneg z (hKU hz)
    have hcl := (abs_le.1 (hw_close z hz).1).1
    dsimp only [q]; linarith
  have hq_dt : ∀ z, scalarTimeDerivative q z = scalarTimeDerivative w z := fun z => by
    simp [q, scalarTimeDerivative, deriv_add_const]
  have hq_hess : ∀ z, scalarSpatialHessian q z = scalarSpatialHessian w z := fun z => by
    ext i j
    have hgrad : (fun x : Vec N => classicalGradient (fun y => q (z.1, y)) x) =
        fun x => classicalGradient (fun y => w (z.1, y)) x := by
      ext x k; simp [q, classicalGradient, fderiv_add_const]
    simp [scalarSpatialHessian, hgrad]
  have hq_op_eq : ∀ z, parabolicOperator B q z = KrylovEstimate.residual (coefficientAt B) q z := fun z => by
    unfold parabolicOperator KrylovEstimate.residual
    rw [KrylovEstimate.scalarTimeDerivative_eq_timeDerivative q hq_cd z,
      KrylovEstimate.scalarSpatialHessian_eq_velocityHessian q hq_cd z]
  have hF_cont : ContinuousOn (parabolicOperator B q) U := by
    have h1 := KrylovEstimate.continuousOn_residual (coefficientAt B) q hB
      (isScalarC12On_of_contDiff_two hq_cd U)
    exact h1.congr fun z _ => hq_op_eq z
  have hF_bd : ∀ z ∈ K, |parabolicOperator B q z| ≤ δ * (1 + M_B) := fun z hz => by
    rw [hq_op_eq z]
    have hru : KrylovEstimate.residual (fun _ => coefficientAt B z) u z = 0 := by
      unfold KrylovEstimate.residual; linarith [heq z (hKU hz)]
    have hdiff := KrylovEstimate.residual_difference_le (coefficientAt B z) u q z hδ.le (hM_B_bd z hz)
      (by rw [hq_dt]; exact (hw_close z hz).2.1)
      (fun i j => by rw [hq_hess]; exact (hw_close z hz).2.2.2 i j)
    change |KrylovEstimate.residual (fun _ => coefficientAt B z) q z| ≤ δ * (1 + M_B)
    simpa [hru] using hdiff
  have hF_norm : parabolicLpNormOn N (parabolicOperator B q) K ≤ δ * (1 + M_B) * Vconst := by
    have hfin : volume K < ⊤ := hK.measure_lt_top
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
    have hc : MemLp (fun _ : TimeVelocity N => δ * (1 + M_B)) (parabolicExponent N) (volume.restrict K) :=
      memLp_const _
    have hm : AEStronglyMeasurable (parabolicOperator B q) (volume.restrict K) :=
      (hF_cont.mono hKU).aestronglyMeasurable hK.measurableSet
    have hae : ∀ᵐ z ∂volume.restrict K, ‖parabolicOperator B q z‖ ≤ ‖(δ * (1 + M_B) : ℝ)‖ := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le (by linarith))]
      exact hF_bd z hz
    have hmono := ENNReal.toReal_mono hc.eLpNorm_ne_top (eLpNorm_mono_ae hm hae)
    have hconst : lpNorm (fun _ : TimeVelocity N => δ * (1 + M_B)) (parabolicExponent N) (volume.restrict K) =
        δ * (1 + M_B) * Vconst := by
      have h := lpNorm_const_smul (δ * (1 + M_B)) (fun _ : TimeVelocity N => (1 : ℝ))
        (volume.restrict K) (p := parabolicExponent N)
      simpa only [Pi.smul_def, smul_eq_mul, mul_one, coe_nnnorm, norm_eq_abs,
        abs_of_nonneg (show 0 ≤ δ * (1 + M_B) by positivity)] using! h
    exact hmono.trans_eq hconst
  have hloc := hsource K U B q (parabolicOperator B q) t0 v0 r hr hK hKU hU Subset.rfl
    hB hq_cd.contDiffOn hF_cont hq_nonneg (hLower.mono hKU) (hUpper.mono hKU) (fun _ _ => rfl) v hv
  have h1 : u (t0, v0) ≤ q (t0, v0) := by
    have := (abs_le.1 (hw_close _ hsourceMem).1).1; dsimp only [q]; linarith
  have h2 : q (t0 + r ^ 2, v) ≤ u (t0 + r ^ 2, v) + 2 * δ := by
    have := (abs_le.1 (hw_close _ htargetMem).1).2; dsimp only [q]; linarith
  have h3 : hBox * u (t0, v0) ≤ hBox * q (t0, v0) := mul_le_mul_of_nonneg_left h1 hh0.le
  have h4 : C * r ^ ((N : ℝ) / ((N : ℝ) + 1)) * parabolicLpNormOn N (parabolicOperator B q) K ≤
      C * r ^ ((N : ℝ) / ((N : ℝ) + 1)) * (δ * (1 + M_B) * Vconst) :=
    mul_le_mul_of_nonneg_left hF_norm (by positivity)
  have hδK : δ * Kcoeff = η := div_mul_cancel₀ η hKcoeff_pos.ne'
  have hexpand : 2 * δ + C * r ^ ((N : ℝ) / ((N : ℝ) + 1)) * (δ * (1 + M_B) * Vconst) = δ * Kcoeff := by
    dsimp only [Kcoeff]; ring
  linarith

/-- Every nonnegative C¹,² solution satisfies the unit-cylinder Harnack comparison. -/
theorem parabolic_harnack_unit_cylinder_aux
    (N : ℕ) (hN : 1 ≤ N) (lam : ℝ) (hlam : 0 < lam)
    (Lam : ℝ) (hlamLam : lam ≤ Lam) :
    ∃ h : ℝ, 0 < h ∧
      ∀ (B : CoefficientField N) (u : TimeVelocity N → ℝ),
        IsContinuousCoefficientOn B
          (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1,
          (coefficientAt B z).IsSymm) →
        HasLowerEllipticityOn lam B
          (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1) →
        HasUpperEllipticityOn Lam B
          (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1) →
        IsScalarC12On u
          (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1) →
        IsNonnegativeOn u
          (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1,
          scalarTimeDerivative u z =
            matrixContraction (coefficientAt B z) (scalarSpatialHessian u z)) →
        ∀ P ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) ×ˢ
            euclideanBall (0 : Vec N) (1 / 2 : ℝ),
          ∀ P' ∈ Ioo (3 / 4 : ℝ) 1 ×ˢ
              euclideanBall (0 : Vec N) (1 / 2 : ℝ),
            h * u P ≤ u P' := by
  obtain ⟨hBox, hh0, _hh1, hlocal⟩ := local_parabolic_harnack_classical hN hlam hlamLam
  refine ⟨hBox ^ (256 * N), pow_pos hh0 _, ?_⟩
  intro B u hB _hSymm hLower hUpper hu huNonneg heq P hP P' hP'
  let U := Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_euclideanBall _ _)
  let m : ℕ := 256 * N
  let dt := (P'.1 - P.1) / (m : ℝ)
  let r := sqrt dt
  let t : ℕ → ℝ := fun k => P.1 + (k : ℝ) * dt
  let v : ℕ → Vec N := fun k => P.2 + ((k : ℝ) / (m : ℝ)) • (P'.2 - P.2)
  have hgeom := unitCylinder_harnack_link_geometry N hN P P' hP hP'
  change 0 < m ∧ 0 < r ∧ (t 0, v 0) = P ∧ (t m, v m) = P' ∧
    (∀ k < m, t (k + 1) = t k + r ^ 2) ∧
    (∀ k < m, parabolicClosedBox 2 r (t k - r ^ 2) (v k) ⊆ U) ∧
    (∀ k < m, v (k + 1) ∈ velocityCube (v k) (r / 2)) at hgeom
  obtain ⟨_hm, hr, hstart, hend, htstep, hboxes, hvstep⟩ := hgeom
  have hchain : ∀ k ≤ m, hBox ^ k * u P ≤ u (t k, v k) := by
    intro k
    induction k with
    | zero => intro _; simp only [pow_zero, one_mul, hstart, le_refl]
    | succ k ih =>
      intro hk
      have hkm := Nat.lt_of_succ_le hk
      have hlink := hlocal U B u (t k) (v k) r hU hr (hboxes k hkm)
        hB hLower hUpper hu huNonneg heq (v (k + 1)) (hvstep k hkm)
      rw [← htstep k hkm] at hlink
      calc
        hBox ^ (k + 1) * u P = hBox * (hBox ^ k * u P) := by rw [pow_succ]; ring
        _ ≤ hBox * u (t k, v k) := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hkm)) hh0.le
        _ ≤ u (t (k + 1), v (k + 1)) := hlink
  simpa only [hend] using hchain m le_rfl

end HypoellipticAleksandrov.Parabolic
