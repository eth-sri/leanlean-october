module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SmoothHolderGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SmoothLocalStatement
public import HypoellipticAleksandrov.Parabolic.LocalHolder.Holder
public import HypoellipticAleksandrov.Parabolic.AffineScalarCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Real
open SectionTwo
open scoped ContDiff MatrixOrder Matrix.Norms.Elementwise
open Holder MeasureTheory Parabolic Set

/-- The transport forcing is bounded by the physical position differential. -/
theorem abs_position_transport_le {d : ℕ} (u : KineticPoint d → ℝ)
    (P : KineticPoint d) (v : Vec d) :
    |vecDot v (kineticPositionGradient u P)| ≤
      ‖fderiv ℝ (physicalPositionSlice u P) P.position‖ * vecEuclideanNorm v := by
  have he : vecDot v (kineticPositionGradient u P) =
      fderiv ℝ (physicalPositionSlice u P) P.position v := by
    rw [fderiv_apply_eq_vecDot_classicalGradient]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he, ← norm_eq_abs]
  exact ((fderiv ℝ (physicalPositionSlice u P) P.position).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm v) (norm_nonneg _))

/-- The spatial displacement term is bounded by its kinetic Hölder power on the unit ball. -/
theorem position_displacement_le_kinetic_power {d : ℕ} {P Q : KineticPoint d}
    (hP : P.position ∈ euclideanBall 0 (1 / 8 : ℝ))
    (hQ : Q.position ∈ euclideanBall 0 (1 / 8 : ℝ))
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    vecEuclideanNorm (P.position - Q.position) ≤
      kineticIncrement (⟨0, 0, 0⟩ : KineticPoint d) P Q ^ α := by
  let x := vecEuclideanNorm (P.position - Q.position)
  have hx : 0 ≤ x := vecEuclideanNorm_nonneg _
  have hx1 : x ≤ 1 := by
    have h := vecEuclideanNorm_add_le P.position (-Q.position)
    have hp := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mp hP
    have hq := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mp hQ
    simp only [sub_zero] at hp hq
    simp only [vecEuclideanNorm_neg] at h
    change vecEuclideanNorm (P.position + -Q.position) ≤ _ at h
    dsimp only [x]
    change vecEuclideanNorm (P.position + -Q.position) ≤ 1
    linarith only [h, hp, hq]
  have hbase : x ^ (1 / 3 : ℝ) ≤
      kineticIncrement (⟨0, 0, 0⟩ : KineticPoint d) P Q := by
    dsimp only [kineticIncrement]
    simp only [smul_zero, sub_zero]
    exact le_add_of_nonneg_left (add_nonneg (rpow_nonneg (abs_nonneg _) _)
      (vecEuclideanNorm_nonneg _))
  calc
    x ≤ x ^ (α / 3) := by
      simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_ge' hx hx1 (by positivity : 0 ≤ α / 3)
          (by linarith only [hα1] : α / 3 ≤ 1)
    _ = (x ^ (1 / 3 : ℝ)) ^ α := by
      rw [← rpow_mul hx]
      congr 1
      ring
    _ ≤ kineticIncrement (⟨0, 0, 0⟩ : KineticPoint d) P Q ^ α :=
      rpow_le_rpow (rpow_nonneg hx _) hbase hα.le

/-- Parabolic and spatial moduli give an oscillation-normalized kinetic estimate. -/
theorem normalized_holder_from_slice_jets
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α < 1 ∧
      ∀ (A : CoefficientField d), IsSmoothCoefficient A → IsSymmetricCoefficient A →
      HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ (u : KineticPoint d → ℝ),
      ContinuousOn u (closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)) →
      IsKineticC112On u (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) →
      (∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1,
        backwardOperatorOfTimeVelocityCoefficient A u P = 0) →
      (∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) (3 / 4),
        ‖fderiv ℝ (physicalPositionSlice u P) P.position‖ ≤
          K * oscillationOn u (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)) →
      ∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) (1 / 2),
      ∀ Q ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) (1 / 2),
        |u P - u Q| ≤ C * oscillationOn u
          (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) *
          kineticIncrement (⟨0, 0, 0⟩ : KineticPoint d) P Q ^ α := by
  obtain ⟨Cp, α, hCp, hα, hα1, hpar⟩ :=
    parabolic_holder_of_bounded_source hLE d hd lam Lam hlam hLam
  refine ⟨Cp * (1 + K) + K, α, by positivity, hα, hα1, ?_⟩
  intro A hA hs hlo hhi u hc hu he hdx P hP Q hQ
  let Z : KineticPoint d := ⟨0, 0, 0⟩
  let D := backwardCylinder Z 1
  let O := oscillationOn u D
  obtain ⟨habc, hbbc⟩ := bounded_values_of_compact
    (isCompact_closure_backwardCylinder Z 1 (by norm_num)) hc
  have hab := habc.mono (image_mono subset_closure)
  have hbb := hbbc.mono (image_mono subset_closure)
  have hO : 0 ≤ O := oscillationOn_nonneg (backwardCylinder_nonempty Z (by norm_num)) hab hbb
  obtain ⟨hPt, hPx⟩ := holder_half_coordinates hP
  obtain ⟨hQt, hQx⟩ := holder_half_coordinates hQ
  have houter : ∀ z ∈ scalarParabolicOpenCylinder (-1 / 4) 0
      (euclideanBall (0 : Vec d) (1 / 2)),
      z ∈ scalarParabolicOpenCylinder (-9 / 16) 0 (euclideanBall 0 (3 / 4)) := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2⟩,
      euclideanBall_mono (by norm_num) (by norm_num) hz.2⟩
  let B : KineticPoint d := ⟨-1 / 2, 0, 0⟩
  have hB : B ∈ D := by
    norm_num [B, D, Z, backwardCylinder, relativePosition, euclideanBall,
      euclideanSqDist, vecNormSq, vecDot]
  let w : TimeVelocity d → ℝ := fun z => 1 * u ⟨z.1, P.position, z.2⟩ + -u B
  obtain ⟨hw, hwe⟩ := normalized_slice_equation A u hu he P.position hPx
  have hw' := hw.const_mul_add_const 1 (-u B)
  have hwb : ∀ z ∈ scalarParabolicOpenCylinder (-9 / 16) 0
      (euclideanBall (0 : Vec d) (3 / 4)), |w z| ≤ (1 + K) * O := by
    intro z hz
    have h := abs_sub_le_oscillationOn hab hbb (normalized_slice_mem P.position hPx z hz) hB
    have hKO := mul_nonneg hK hO
    dsimp only [w]
    simp only [one_mul, ← sub_eq_add_neg]
    dsimp only [O]
    linarith only [h, hKO]
  have hwf : ∀ z ∈ scalarParabolicOpenCylinder (-9 / 16) 0
      (euclideanBall (0 : Vec d) (3 / 4)),
      |scalarTimeDerivative w z - matrixContraction (coefficientAt A z)
        (scalarSpatialHessian w z)| ≤ (1 + K) * O := by
    intro z hz
    rw [scalarTimeDerivative_const_mul_add_const,
      scalarSpatialHessian_const_mul_add_const]
    simp only [one_mul, one_smul]
    rw [hwe z hz, abs_neg]
    have ht := abs_position_transport_le u ⟨z.1, P.position, z.2⟩ z.2
    have hv : vecEuclideanNorm z.2 ≤ 1 := by
      have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mp hz.2
      simp only [sub_zero] at h
      linarith only [h]
    have hbound := hdx _ (holder_slice_mem_inner P.position hPx z hz)
    have h := ht.trans (mul_le_mul hbound hv (vecEuclideanNorm_nonneg _) (mul_nonneg hK hO))
    linarith only [h, hO]
  have hslice := hpar A hA hs hlo hhi w ((1 + K) * O) (by positivity) hw'
    hwb hwf (P.time, P.velocity) hPt (Q.time, Q.velocity) hQt
  have hslice' : |u P - u ⟨Q.time, P.position, Q.velocity⟩| ≤
      Cp * ((1 + K) * O) * parabolicDistance (P.time, P.velocity) (Q.time, Q.velocity) ^ α := by
    convert hslice using 1
    dsimp only [w]
    congr 1
    ring
  have hdiff : ∀ x ∈ euclideanBall (0 : Vec d) (1 / 8),
      DifferentiableAt ℝ (fun x => u ⟨Q.time, x, Q.velocity⟩) x := by
    intro x hx
    exact ((hu.positionSlice_contDiffAt
      (normalized_slice_mem x hx _ (houter _ hQt))).differentiableAt (by norm_num))
  have hbound : ∀ x ∈ euclideanBall (0 : Vec d) (1 / 8),
      ‖fderiv ℝ (fun x => u ⟨Q.time, x, Q.velocity⟩) x‖ ≤ K * O := by
    intro x hx
    exact hdx _ (holder_slice_mem_inner x hx _ (houter _ hQt))
  have hspace := Convex.norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (convex_euclideanBall (0 : Vec d) (1 / 8)) hQx hPx
  have hspace' : |u ⟨Q.time, P.position, Q.velocity⟩ - u Q| ≤
      K * O * vecEuclideanNorm (P.position - Q.position) := by
    rw [norm_eq_abs] at hspace
    exact hspace.trans (mul_le_mul_of_nonneg_left
      (norm_le_vecEuclideanNorm _) (mul_nonneg hK hO))
  have hpdist : parabolicDistance (P.time, P.velocity) (Q.time, Q.velocity) ≤
      kineticIncrement Z P Q := by
    exact le_add_of_nonneg_right (rpow_nonneg (vecEuclideanNorm_nonneg _) _)
  have hdist : 0 ≤ parabolicDistance (P.time, P.velocity) (Q.time, Q.velocity) :=
    add_nonneg (rpow_nonneg (abs_nonneg _) _) (vecEuclideanNorm_nonneg _)
  have hpower := rpow_le_rpow hdist hpdist hα.le
  have hxpower := position_displacement_le_kinetic_power hPx hQx hα hα1
  calc
    |u P - u Q| ≤ |u P - u ⟨Q.time, P.position, Q.velocity⟩| +
        |u ⟨Q.time, P.position, Q.velocity⟩ - u Q| := abs_sub_le _ _ _
    _ ≤ Cp * ((1 + K) * O) * parabolicDistance (P.time, P.velocity) (Q.time, Q.velocity) ^ α +
        K * O * vecEuclideanNorm (P.position - Q.position) := add_le_add hslice' hspace'
    _ ≤ Cp * ((1 + K) * O) * kineticIncrement Z P Q ^ α +
        K * O * kineticIncrement Z P Q ^ α := by gcongr
    _ = (Cp * (1 + K) + K) * O * kineticIncrement Z P Q ^ α := by ring

/-- Smooth time--velocity coefficients with pointwise bounds meet the Section 2 premises. -/
theorem sectionTwo_of_smooth_bounds {d : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) {A : CoefficientField d}
    (hA : IsSmoothCoefficient A) (hs : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A) :
    IsSectionTwoCoefficient lam Lam A := by
  refine ⟨hlam, hLam, ?_, hs, hlo, hhi⟩
  intro i j
  have hentry :=
    (contDiff_apply_apply ℝ ℝ i j).comp hA
  exact hentry.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

/-- The exact joint smooth conditions follows from the sole authorized LA-08 input. -/
theorem smoothLocalRegularityStatement_holds_of_spatial_bounds
    (hsp : ∀ (_hH : HormanderHypoellipticityStatement)
      (_hLE : LiebermanEllipsoidDirichletStatement)
      (d : ℕ) (_hd : 1 ≤ d) (lam Lam : ℝ) (_hlam : 0 < lam) (_hLam : lam ≤ Lam),
      ∃ C_m : ℕ → ℝ, (∀ m, 0 ≤ C_m m) ∧
        ∀ (A : CoefficientField d), IsSectionTwoCoefficient lam Lam A →
        ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
        ∀ (u : KineticPoint d → ℝ),
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
          backwardOperatorOfTimeVelocityCoefficient A u P = 0) →
        (∀ P ∈ backwardCylinder P₀ R,
          ContDiffAt ℝ (⊤ : ℕ∞) (physicalPositionSlice u P) P.position) ∧
        ∀ (m : ℕ), 1 ≤ m → ∀ P ∈ backwardCylinder P₀ (3 * R / 4),
          R ^ (3 * m) * ‖iteratedFDeriv ℝ m (physicalPositionSlice u P) P.position‖ ≤
            C_m m * oscillationOn u (backwardCylinder P₀ R)) :
    SmoothLocalRegularityStatement := by
  intro hH hLE d hd lam Lam hlam hLam
  obtain ⟨C_m, hCm, hspatial⟩ := hsp hH hLE d hd lam Lam hlam hLam
  obtain ⟨C, α, hC, hα, hα1, hholder⟩ :=
    normalized_holder_from_slice_jets hLE d hd lam Lam hlam hLam (C_m 1) (hCm 1)
  refine ⟨C_m, C, α, hCm, hC, hα, hα1, ?_⟩
  intro A hA hs hloAE hhiAE P₀ R hR u hc hu he
  obtain ⟨hlo, hhi⟩ := TheoremA.ellipticity_of_smooth_ae hA hloAE hhiAE
  have hsec := sectionTwo_of_smooth_bounds hlam hLam hA hs hlo hhi
  obtain ⟨hsm, hder⟩ := hspatial A hsec P₀ R hR u hc hu he
  refine ⟨hsm, hder, ?_⟩
  let Z : KineticPoint d := ⟨0, 0, 0⟩
  let U := kineticPullback u P₀ R
  let B := kineticPullbackCoefficient A P₀ R
  have hB := kineticPullbackCoefficient_smooth hA P₀ R
  obtain ⟨hBs, hBlo, hBhi⟩ := kineticPullbackCoefficient_bounds hs hlo hhi P₀ R
  obtain ⟨hU, hUe⟩ := kineticPullback_normalized P₀ hR hu hA he
  have hUc := continuousOn_kineticPullback_closure P₀ hR hc
  have hBsec := sectionTwo_of_smooth_bounds hlam hLam hB hBs hBlo hBhi
  have hUae : ∀ᵐ P ∂volume.restrict (backwardCylinder Z 1),
      backwardOperatorOfTimeVelocityCoefficient B U P = 0 := by
    filter_upwards [ae_restrict_mem (isOpen_backwardCylinder Z 1 (by norm_num)).measurableSet]
      with P hP
    exact hUe P hP
  have hgrad : ∀ P ∈ backwardCylinder Z (3 / 4),
      ‖fderiv ℝ (physicalPositionSlice U P) P.position‖ ≤
        C_m 1 * oscillationOn U (backwardCylinder Z 1) := by
    intro P hP
    have hg := (hspatial B hBsec Z 1 (by norm_num) U hUc hU hUae).2 1 (by norm_num) P
      (by simpa only [mul_one] using hP)
    simpa only [one_pow, one_mul, norm_iteratedFDeriv_one] using hg
  have hmod := hholder B hB hBs hBlo hBhi U hUc hU hUe hgrad
  intro P hP Q hQ
  let p := kineticAffineInverse P₀ R P
  let q := kineticAffineInverse P₀ R Q
  have hp : kineticAffine P₀ R p = P := kineticAffine_apply_inverse P₀ hR.ne' P
  have hq : kineticAffine P₀ R q = Q := kineticAffine_apply_inverse P₀ hR.ne' Q
  have hp' : p ∈ backwardCylinder Z (1 / 2) := by
    apply (kineticAffine_mem_radius P₀ p hR (by norm_num : (0 : ℝ) < 1 / 2)).mp
    simpa only [hp, mul_one_div] using hP
  have hq' : q ∈ backwardCylinder Z (1 / 2) := by
    apply (kineticAffine_mem_radius P₀ q hR (by norm_num : (0 : ℝ) < 1 / 2)).mp
    simpa only [hq, mul_one_div] using hQ
  have h := hmod p hp' q hq'
  have hi := kineticIncrement_kineticAffine P₀ p q hR
  rw [hp, hq] at hi
  have ho := oscillationOn_kineticPullback u P₀ hR
  change |u (kineticAffine P₀ R p) - u (kineticAffine P₀ R q)| ≤ _ at h
  rw [hp, hq] at h
  rw [ho, ← hi] at h
  exact h

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
