module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.GaussianBarrierVelocity
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic

/-! # Exact velocity-Hessian scaling of the source cutoff -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

open Parabolic Scaling

section
variable {d : ℕ}

/-- The velocity slice of the unit product cutoff. -/
def unitCutoffVelocitySlice
    (f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ) (Q : KineticPoint d) : PDE.Vec d → ℝ :=
  fun w => f (Q.time, (Q.position, w))

section
variable {f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- The physical velocity Hessian scales by level times inverse-square radius. -/
theorem scaledUnitCutoff_velocityHessian (P₀ P : KineticPoint d) R ell :
    kineticVelocityHessian (scaledUnitCutoff f P₀ R ell) P =
      (ell * (R ^ 2)⁻¹) • sliceHessian
        (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
        (kineticAffineInverse P₀ R P).velocity := by
  let Q := kineticAffineInverse P₀ R P
  let g := unitCutoffVelocitySlice f Q
  let w₀ := -(R⁻¹ • P₀.velocity)
  have hg : ContDiff ℝ 2 g :=
    (hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le (by simp)
  have heq : (fun w => scaledUnitCutoff f P₀ R ell
      ⟨P.time, P.position, w⟩) = fun w => ell * g (w₀ + R⁻¹ • w) := by
    funext w
    change ell * f ((P.time - P₀.time) / R ^ 2,
      ((R ^ 3)⁻¹ • relativePosition P₀ P, R⁻¹ • (w - P₀.velocity))) =
        ell * f ((P.time - P₀.time) / R ^ 2,
          ((R ^ 3)⁻¹ • relativePosition P₀ P, w₀ + R⁻¹ • w))
    have hv : R⁻¹ • (w - P₀.velocity) = w₀ + R⁻¹ • w := by
      ext i
      simp [w₀]
      ring
    rw [hv]
  have hbase : w₀ + R⁻¹ • P.velocity = Q.velocity := by
    ext i
    simp [w₀, Q, kineticAffineInverse, relativeVelocity]
    ring
  have hgmap : ContDiff ℝ 2 (fun w => g (w₀ + R⁻¹ • w)) := by fun_prop
  rw [kineticVelocityHessian_eq_sliceHessian, heq,
    sliceHessian_const_mul ell hgmap.contDiffAt,
    sliceHessian_affine (g := g) (y₀ := w₀) (c := R⁻¹) hg.contDiffAt, hbase]
  simp only [smul_smul, inv_pow]
  rfl

/-- The physical backward operator is the exact inverse-square unit jet expression. -/
theorem scaledUnitCutoff_backwardOperator A
    P₀ P R ell :
    backwardOperator A (scaledUnitCutoff f P₀ R ell) P =
      ell * (R ^ 2)⁻¹ *
        (fderiv ℝ f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))
          (1, ((kineticAffineInverse P₀ R P).velocity, 0)) -
          matrixContraction (fullKineticCoefficientAt A P)
            (sliceHessian (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
              (kineticAffineInverse P₀ R P).velocity)) := by
  have scaledUnitCutoff_transport :
    kineticTimeDerivative (scaledUnitCutoff f P₀ R ell) P +
    PDE.vecDot P.velocity (kineticPositionGradient (scaledUnitCutoff f P₀ R ell) P) =
    ell * (R ^ 2)⁻¹ *
      fderiv ℝ f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))
        (1, ((kineticAffineInverse P₀ R P).velocity, 0)) := by
    let Q := kineticAffineInverse P₀ R P
    have hq : KineticPoint.equivProd d
        (kineticAffineInverse P₀ R
          ⟨P.time + 0, P.position + (0 : ℝ) • P.velocity, P.velocity⟩) =
        KineticPoint.equivProd d Q := by simp [Q]
    have hd := (hf.differentiable (by simp)).differentiableAt
      (x := KineticPoint.equivProd d Q)
    rw [← hq] at hd
    have hsame := by
      have contDiff_rawLift_scaledUnitCutoff : ContDiff ℝ (⊤ : ℕ∞) (rawLift (scaledUnitCutoff f P₀ R ell)) :=
        contDiff_const.mul (hf.comp (contDiff_kineticAffineInverse_prod P₀ R))
      apply (hasDerivAt_kinetic_transport
        ((contDiff_rawLift_scaledUnitCutoff).differentiable (by simp)).differentiableAt
          (P := P)).unique
      simpa [scaledUnitCutoff, hq] using
        (hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_inverse_transport P₀ P R)).const_mul ell
    have hv : ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) =
        (R ^ 2)⁻¹ • ((1, (Q.velocity, 0)) : ℝ × (PDE.Vec d × PDE.Vec d)) := by
      ext i
      all_goals simp [Q, kineticAffineInverse, relativeVelocity]
      all_goals ring
    rw [hsame, hv, map_smul]
    ring
  rw [backwardOperator_apply, scaledUnitCutoff_transport,
    scaledUnitCutoff_velocityHessian hf, matrixContraction_smul_right]
  ring

end

end

/-! # Continuous raw-coordinate jets of the smooth unit cutoff -/

/-- An affine slice Hessian is the restriction of the ambient second derivative. -/
theorem sliceHessian_comp_affine_embedding {d} {E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f} (hf : ContDiff ℝ 2 f)
    {ι} (hιc : ContDiff ℝ 2 ι)
    {J : PDE.Vec d →L[ℝ] E} (hι : ∀ x, HasFDerivAt ι J x)
    x i j :
    sliceHessian (fun w => f (ι w)) x i j =
      fderiv ℝ (fderiv ℝ f) (ι x) (J (PDE.basisVec i)) (J (PDE.basisVec j)) := by
  have hg : ContDiffAt ℝ 2 (fun w => f (ι w)) x := (hf.comp hιc).contDiffAt
  rw [sliceHessian_apply_eq_sndFDeriv hg]
  have hfd : ∀ w, fderiv ℝ (fun z => f (ι z)) w = (fderiv ℝ f (ι w)).comp J :=
    fun w => (((hf.differentiable (by norm_num)) (ι w)).hasFDerivAt.comp w (hι w)).fderiv
  rw [← fderiv_clm_apply_const_eval
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) (PDE.basisVec j) (PDE.basisVec i)]
  have hfun : (fun w => fderiv ℝ (fun z => f (ι z)) w (PDE.basisVec j)) =
      fun w => fderiv ℝ f (ι w) (J (PDE.basisVec j)) := by
    funext w
    rw [hfd]
    rfl
  rw [hfun]
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (ι x)
  rw [show (fun w => fderiv ℝ f (ι w) (J (PDE.basisVec j))) =
    (fderiv ℝ f · (J (PDE.basisVec j))) ∘ ι from rfl,
      (((hdf.clm_apply (differentiableAt_const (J (PDE.basisVec j)))).hasFDerivAt).comp x (hι x)).fderiv]
  simp [ContinuousLinearMap.comp_apply]
  rw [fderiv_clm_apply_const_eval hdf]

section
variable {d : ℕ} {f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- The unit velocity Hessian depends continuously on the physical point. -/
theorem continuous_unitCutoffVelocityHessian :
    Continuous (fun Q : KineticPoint d =>
      sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h0 := (((((hf.of_le (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).fderiv_right
    (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous).comp (KineticPoint.homeomorphProd d).continuous).clm_apply
    (continuous_const (y := ((0, (0, PDE.basisVec i)) : ℝ × (PDE.Vec d × PDE.Vec d))))
  exact (h0.clm_apply (continuous_const)).congr (fun Q => (show sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity i j = fderiv ℝ (fderiv ℝ f) (KineticPoint.equivProd d Q) (0, (0, PDE.basisVec i)) (0, (0, PDE.basisVec j)) from by
        have h := sliceHessian_comp_affine_embedding (hf.of_le (by simp))
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
            (fun w => (hasFDerivAt_const Q.time w).prodMk
              ((hasFDerivAt_const Q.position w).prodMk (hasFDerivAt_id w))) Q.velocity i j
        exact h).symm)

/-- The unit transport derivative depends continuously on the physical point. -/
theorem continuous_unitCutoffTransport :
    Continuous (fun Q =>
      fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0))) := by
  have h0 := ((hf.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).fderiv_right
    (m := 1) (by norm_num)).continuous.comp (KineticPoint.homeomorphProd d).continuous
  exact h0.clm_apply
    (continuous_const.prodMk (continuous_velocity.prodMk continuous_const))

end

open Set MeasureTheory
open scoped MatrixOrder

/-! # Uniform almost-everywhere operator bound for the physical near-full cutoff -/

section
variable {d : ℕ} {f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- The unit jet expression is jointly continuous in point and matrix entries. -/
theorem continuous_unitCutoffJet :
    Continuous (fun z : KineticPoint d × PDE.Mat d =>
      fderiv ℝ f (KineticPoint.equivProd d z.1) (1, (z.1.velocity, 0)) -
        matrixContraction z.2 (sliceHessian (unitCutoffVelocitySlice f z.1) z.1.velocity)) := by
  apply ((continuous_unitCutoffTransport hf).comp continuous_fst).sub
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
    ((continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_unitCutoffVelocityHessian hf).comp continuous_fst)))

/-- Ellipticity and exact affine jets yield the source cutoff bound with uniform constants. -/
theorem exists_scaledUnitCutoff_operator_bound Lam :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ lam, 0 < lam →
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ P₀ R ell, 0 < R → 0 ≤ ell →
      ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
        |backwardOperator A (scaledUnitCutoff f P₀ R ell) P| ≤ C₀ * ell * (R ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hbound⟩ :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ Q ∈ closure
    (backwardCylinder ⟨0, 0, 0⟩ 1),
    ∀ B, (∀ i j, |B i j| ≤ |Lam|) →
      |fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0)) -
        matrixContraction B (sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity)| ≤ C₀ := by
    obtain ⟨M, hM⟩ := ((isCompact_closure_backwardCylinder _ 1 (by norm_num)).prod
      (isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc)))).exists_bound_of_continuousOn
      (continuous_unitCutoffJet hf).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun Q hQ B hB => ?_⟩
    exact (show |fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0)) -
      matrixContraction B (sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity)| ≤ M by
        exact hM (Q, B) ⟨hQ, (fun i j => abs_le.mp (hB i j))⟩).trans (le_max_left _ _)
  refine ⟨C₀, hC₀, fun lam hlam A hA P₀ R ell hR hell => ?_⟩
  filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet,
    ae_restrict_of_ae hA.2.2.1, ae_restrict_of_ae hA.2.2.2] with P hP hl hu
  have hunit : kineticAffineInverse P₀ R P ∈
      backwardCylinder ⟨0, 0, 0⟩ 1 := by
    apply (kineticAffine_mem_cylinder P₀ _ hR).mp
    simpa only [kineticAffine_apply_inverse P₀ hR.ne' P] using hP
  have hb := hbound _ (subset_closure hunit) _ (fun i j =>
    (HypoellipticAleksandrov.abs_apply_le_of_loewner hlam hl hu i j).trans (le_abs_self Lam))
  rw [scaledUnitCutoff_backwardOperator hf, abs_mul,
    abs_of_nonneg (mul_nonneg hell (inv_nonneg.mpr (sq_nonneg R)))]
  calc
    _ ≤ ell * (R ^ 2)⁻¹ * C₀ :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hell (inv_nonneg.mpr (sq_nonneg R)))
    _ = C₀ * ell * (R ^ 2)⁻¹ := by ring

end

open scoped ENNReal

/-! # Measurability and finite localized source norm for the near-full cutoff -/

/-! # Quantitative source localization to the strict sublevel set -/

/-- A bounded localized positive source is controlled by the strict-sublevel volume. -/
theorem localizedSource_norm_le_sublevel_volume {d} (A : FullKineticCoefficient d)
    {psi u} {Q} (hQ : IsOpen Q)
    (hQfinite : volume Q ≠ ⊤) (hpsi : ContinuousOn psi Q) (hu : ContinuousOn u Q)
    (hopm : Measurable (backwardOperator A psi)) ell B p
    (hB : 0 ≤ B) (hp : 1 ≤ p) (hlevel : ∀ P ∈ Q, psi P ≤ ell)
    (hop : ∀ᵐ P ∂(volume.restrict Q), |backwardOperator A psi P| ≤ B) :
    (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p) (volume.restrict Q)).toReal ≤
      B * (volume ({P | u P < ell} ∩ Q)).toReal ^ (1 / p) := by
  let E := {P | u P < ell} ∩ Q
  have hE : MeasurableSet E := by
    simpa [E, Set.preimage, mem_Iio, inter_comm] using
      (hu.isOpen_inter_preimage hQ (isOpen_Iio)).measurableSet
  have hbound : ∀ᵐ P ∂volume.restrict Q,
      ‖localizedSource A psi u P‖ ≤ ‖E.indicator (fun _ => B) P‖ := by
    filter_upwards [ae_restrict_mem hQ.measurableSet, hop] with P hP hb
    by_cases hs : u P < psi P
    · have hPE : P ∈ E := ⟨hs.trans_le (hlevel P hP), hP⟩
      rw [indicator_of_mem hPE]
      simp only [localizedSource, indicator, mem_ofPred_eq, hs, ite_true, Real.norm_eq_abs,
        abs_of_nonneg hB, abs_of_nonneg (le_max_right (backwardOperator A psi P) 0)]
      grind
    · simp only [localizedSource, indicator, mem_ofPred_eq, hs, ite_false, norm_zero]
      exact norm_nonneg _
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have hnorm := eLpNorm_mono_ae (p := ENNReal.ofReal p)
    (by
      have hm : AEStronglyMeasurable
          ((Q ∩ {P | u P < psi P}).indicator
            (fun P => max (backwardOperator A psi P) 0)) volume :=
        ((hopm.max measurable_const).aestronglyMeasurable).indicator (by
          simpa [Set.preimage, mem_Ioi, Pi.sub_apply, sub_pos] using
            ((hpsi.sub hu).isOpen_inter_preimage hQ (isOpen_Ioi (a := 0))).measurableSet)
      apply hm.restrict.congr
      filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
      simp [localizedSource, indicator, hP]) hbound
  rw [eLpNorm_indicator_const hE.nullMeasurableSet
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top] at hnorm
  have hmeasure : (volume.restrict Q) E = volume E := by
    rw [Measure.restrict_apply hE, inter_eq_left.mpr inter_subset_right]
  rw [hmeasure, ENNReal.toReal_ofReal hp0.le] at hnorm
  simpa [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hB, ENNReal.toReal_ofReal hB,
    ← ENNReal.toReal_rpow] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg
        (one_div_nonneg.mpr hp0.le) (measure_ne_top_of_subset inter_subset_right hQfinite))) hnorm

/-! # Exact volume scaling and the homogeneous cancellation in the near-full estimate -/

/-! # The source nearly-full superlevel estimate with uniform constants -/

/-- The source near-full estimate, with the nonnegative constant needed by its threshold. -/
theorem near_full_with_nonneg_constant d Lam p C_A (hp : 1 ≤ p) :
    ∃ C₁, 0 ≤ C₁ ∧ ∀ lam, 0 < lam → lam ≤ Lam →
      ∀ A, FullElliptic lam Lam A →
      ∀ P₀ R ell eta,
        0 < R → 0 ≤ ell → 0 < eta → eta < 1 →
      ∀ O, IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
      ∀ u, (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
          (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
      ∀ P ∈ kineticAffine P₀ R '' cap d, (1 - C₁ * eta ^ (1 / p)) * ell ≤ u P := by
  let e := KineticPoint.homeomorphProd d
  have hK := (isCompact_closure_cap d).image e.continuous
  obtain ⟨U, hU, hKU, hUQ, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK
      (e.isOpen_image.mpr (isOpen_backwardCylinder _ _ (by norm_num))) (image_mono (cap_compact_inside d).2)
  obtain ⟨f, hf, hrange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤)) hU hK.isClosed hKU
  have hrange := fun z => hrange (mem_range_self z)
  have hcap : ∀ P ∈ closure (cap d), f (KineticPoint.equivProd d P) = 1 := by
    intro P hP
    exact (hone _).mp (mem_image_of_mem e hP)
  have hsupport : tsupport f ⊆ KineticPoint.equivProd d '' backwardCylinder ⟨0, 0, 0⟩ 1 := by
    change closure (Function.support f) ⊆ _
    rw [hsupport]
    exact hUQ
  obtain ⟨C₀, hC₀, hop⟩ := exists_scaledUnitCutoff_operator_bound hf Lam
  let V := (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal
  let C₁ := max C_A 0 * C₀ * V ^ (1 / p)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hCA : 0 ≤ max C_A 0 := le_max_right _ _
  refine ⟨C₁, mul_nonneg (mul_nonneg hCA hC₀) (Real.rpow_nonneg hV _), ?_⟩
  intro lam hlam hLam A hA P₀ R ell eta hR hell heta heta1 O hO hQO u hu0 hu hdensity P hP
  let Q := backwardCylinder P₀ R
  let psi := scaledUnitCutoff f P₀ R ell
  have hQU := subset_closure.trans hQO
  have hEll := And.intro hlam hLam
  have hEta : eta ∈ Ioo 0 1 := ⟨heta, heta1⟩
  have hB :=
    mul_nonneg (mul_nonneg hC₀ hell) (inv_nonneg.mpr (sq_nonneg R))
  have hsmooth : IsSmoothNear (scaledUnitCutoff f P₀ R ell) (closure Q) := by
    refine ⟨univ, isOpen_univ, subset_univ (closure Q), ?_⟩
    exact (contDiff_const.mul (hf.comp (contDiff_kineticAffineInverse_prod P₀ R))).contDiffOn
  have hpsi := hsmooth.continuousOn
  have hnorm := localizedSource_norm_le_sublevel_volume A
    (isOpen_backwardCylinder P₀ R hR) (volume_backwardCylinder_lt_top P₀ hR).ne
    (hpsi.mono subset_closure) (hu.1.mono hQU)
    (by
      have hC : Measurable (fun P => matrixContraction (fullKineticCoefficientAt A P)
          (sliceHessian (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
            (kineticAffineInverse P₀ R P).velocity)) := by
        apply Finset.measurable_sum
        intro i _
        apply Finset.measurable_sum
        intro j _
        exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA.1)).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            ((continuous_unitCutoffVelocityHessian hf).comp
              (continuous_kineticAffineInverse P₀ R)).measurable))
      have h := (measurable_const (a := ell * (R ^ 2)⁻¹)).mul ((((continuous_unitCutoffTransport hf).comp
        (continuous_kineticAffineInverse P₀ R)).measurable).sub hC)
      convert h using 1
      funext P
      exact scaledUnitCutoff_backwardOperator hf A P₀ P R ell)
    ell (C₀ * ell * (R ^ 2)⁻¹) p hB hp
    (fun T _ => (show 0 ≤ scaledUnitCutoff f P₀ R ell T ∧ scaledUnitCutoff f P₀ R ell T ≤ ell from by
        obtain ⟨h0, h1⟩ := hrange (KineticPoint.equivProd d (kineticAffineInverse P₀ R T))
        exact ⟨mul_nonneg hell h0, (mul_le_mul_of_nonneg_left h1 hell).trans_eq (mul_one ell)⟩).2) (hop lam hEll.1 A hA P₀ R ell hR hell)
  have near_full_sublevel_volume :
    (volume ({P | u P < ell} ∩ backwardCylinder P₀ R)).toReal ≤
    eta * (volume (backwardCylinder P₀ R)).toReal := by
    let Q := backwardCylinder P₀ R
    let E := {P | u P < ell} ∩ Q
    have hE : MeasurableSet E := by
      have heq : E = (O ∩ u ⁻¹' Iio ell) ∩ Q := by
        ext P
        exact ⟨fun h => ⟨⟨hQU h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      rw [heq]
      exact ((hu.1.isOpen_inter_preimage hO isOpen_Iio).inter
        (isOpen_backwardCylinder P₀ R hR)).measurableSet
    have hdiff : Q \ E = {P | ell ≤ u P} ∩ Q := by
      ext P
      simp
      constructor
      · rintro ⟨hP, h⟩
        exact ⟨le_of_not_gt (h ⟨·, hP⟩), hP⟩
      · rintro ⟨huP, hP⟩
        exact ⟨hP, fun h => (not_lt_of_ge huP) h.1⟩
    have hsum := measureReal_inter_add_sdiff hE
      (volume_backwardCylinder_lt_top P₀ hR).ne
    rw [inter_eq_right.mpr inter_subset_right, hdiff] at hsum
    change (volume E).toReal + (volume ({P | ell ≤ u P} ∩ Q)).toReal =
      (volume Q).toReal at hsum
    linarith
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg
    near_full_sublevel_volume
    (one_div_nonneg.mpr (lt_of_lt_of_le zero_lt_one hp).le)
  have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_left hrpow hB)
  rw [show (volume (backwardCylinder P₀ R)).toReal = R ^ (4 * d + 2) * (volume (backwardCylinder ⟨0, 0, 0⟩ 1)).toReal from by
      rw [← kineticAffine_image_unitCylinder P₀ hR, volume_kineticAffine_image P₀ hR,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hR _).le],
    Real.mul_rpow hEta.1.le (mul_nonneg (pow_pos hR _).le hV),
    Real.mul_rpow (pow_pos hR _).le hV] at hnorm'
  have hmul : max C_A 0 * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
      (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p) (volume.restrict Q)).toReal ≤
        C₁ * eta ^ (1 / p) * ell := by
    calc
      _ ≤ max C_A 0 * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
          (C₀ * ell * (R ^ 2)⁻¹ *
            (eta ^ (1 / p) * ((R ^ (4 * d + 2)) ^ (1 / p) * V ^ (1 / p)))) :=
        mul_le_mul_of_nonneg_left hnorm' (mul_nonneg hCA (Real.rpow_nonneg hR.le _))
      _ = C₁ * eta ^ (1 / p) * ell := by
        calc
          _ = max C_A 0 * C₀ * V ^ (1 / p) * eta ^ (1 / p) * ell *
              (R ^ (2 - (4 * (d : ℝ) + 2) / p) * (R ^ 2)⁻¹ *
                (R ^ (4 * d + 2)) ^ (1 / p)) := by ring
          _ = _ := by have near_full_radius_cancellation : R ^ (2 - (4 * (d : ℝ) + 2) / p) * (R ^ 2)⁻¹ * (R ^ (4 * d + 2)) ^ (1 / p) = 1 := by
                        rw [← Real.rpow_natCast, ← Real.rpow_neg hR.le,
                          ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
                          ← Real.rpow_add hR, ← Real.rpow_add hR]
                        have heq : 2 - (4 * (d : ℝ) + 2) / p + -(2 : ℝ) +
                            (4 * d + 2 : ℕ) * (1 / p) = 0 := by
                          push_cast
                          ring
                        norm_num only [Nat.cast_ofNat]
                        rw [heq, Real.rpow_zero]
                      rw [near_full_radius_cancellation, mul_one]
  have hPunit : P ∈ Q := by
    obtain ⟨T, hT, rfl⟩ := hP
    exact (kineticAffine_mem_cylinder P₀ T hR).mpr
      ((cap_compact_inside d).2 (subset_closure hT))
  have hpoint := (le_csSup ((isCompact_closure_backwardCylinder P₀ R hR).bddAbove_image
    (hpsi.sub (hu.1.mono hQO))) (mem_image_of_mem (fun T => psi T - u T)
    (subset_closure hPunit))).trans (hu.nonnegative_constant.2 P₀ R hR hQO psi hsmooth)
  have hplateau : psi P = ell := scaledUnitCutoff_eq_level hcap P₀ hR ell hP
  rw [hplateau] at hpoint
  change _ ≤ _ at hpoint
  have hlast := hpoint.trans (add_le_add (by
    apply csSup_le ((kineticBoundary_nonempty P₀ hR).image _)
    rintro _ ⟨T, hT, rfl⟩
    change max (scaledUnitCutoff f P₀ R ell T - u T) 0 ≤ 0
    rw [show scaledUnitCutoff f P₀ R ell T = 0 from by
        have hz : f (KineticPoint.equivProd d (kineticAffineInverse P₀ R T)) = 0 := by
          by_contra hn
          obtain ⟨Q, hQ, hEq⟩ := hsupport (subset_closure (show KineticPoint.equivProd d
            (kineticAffineInverse P₀ R T) ∈ Function.support f from hn))
          rw [(KineticPoint.equivProd d).injective hEq] at hQ
          have ha := (kineticAffine_mem_cylinder P₀ _ hR).mpr hQ
          rw [kineticAffine_apply_inverse P₀ hR.ne' T] at ha
          exact (kineticBoundary_not_mem_backwardCylinder hT) ha
        simp [scaledUnitCutoff, hz], zero_sub]
    exact max_le (neg_nonpos.mpr (hu0 T (hQO hT.1))) le_rfl) hmul)
  simp only [zero_add] at hlast
  linarith only [hlast]

/-! # Uniform density threshold for the near-full estimate -/

end HypoellipticAleksandrov.KineticAleksandrov.Holder
