module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.ReferenceGeometryBasic
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationDimensionless
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.TerminalLevelArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.MacroscopicPropagationCorridor
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockBoundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
open PDE Real
open Set MeasureTheory Covering

variable (d : ℕ)

/-- The source normalized corridor parameters recover their exact physical values. -/
theorem stack_propagation_scaling (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (1 / (32 * ((m : ℝ) + 1))) * (((m : ℝ) + 1) * r ^ 2) = r ^ 2 / 32 ∧
      (stackAcceleration m * sqrt ((m : ℝ) + 1)) /
        sqrt (((m : ℝ) + 1) * r ^ 2) = stackAcceleration m / r ∧
      (1 / (1024 * (((m : ℝ) + 1) ^ (3 / 2 : ℝ)))) *
        (((m : ℝ) + 1) * r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 / (2 * 8 ^ 3) ∧
      (1 / (16 * sqrt ((m : ℝ) + 1))) *
        sqrt (((m : ℝ) + 1) * r ^ 2) = r / 16 := by
  have hM : 0 < (m : ℝ) + 1 := by positivity
  have hs := (sqrt_pos.mpr hM).ne'
  have hp : ((m : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 :=
    (rpow_pos_of_pos hM _).ne'
  have hsqrt : sqrt (((m : ℝ) + 1) * r ^ 2) =
      sqrt ((m : ℝ) + 1) * r := by
    rw [sqrt_mul hM.le, sqrt_sq_eq_abs, abs_of_pos hr]
  have hpow : (((m : ℝ) + 1) * r ^ 2) ^ (3 / 2 : ℝ) =
      ((m : ℝ) + 1) ^ (3 / 2 : ℝ) * r ^ 3 := by
    rw [mul_rpow hM.le (sq_nonneg r), ← rpow_natCast r 2,
      ← rpow_mul hr.le]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · rw [hsqrt]
    field_simp
  · rw [hpow]
    norm_num
    field_simp
  · rw [hsqrt]
    field_simp

/-- The exact source acceleration bound for reference travel paths. -/
def macroscopicAcceleration (m : ℕ) : ℝ := 6 * ((m : ℝ) + 5) + 8

/-- The minimum duration and widths recover their physical values at every scale. -/
theorem macroscopic_propagation_scaling (m : ℕ) (r0 : ℝ) {scale : ℝ}
    (hscale : 0 < scale) :
    (r0 ^ 2 / (32 * ((m : ℝ) + 3))) * (((m : ℝ) + 3) * scale ^ 2) =
        (r0 ^ 2 / 32) * scale ^ 2 ∧
      (macroscopicAcceleration m * sqrt ((m : ℝ) + 3)) /
        sqrt (((m : ℝ) + 3) * scale ^ 2) = macroscopicAcceleration m / scale ∧
      (r0 ^ 3 / (1024 * (((m : ℝ) + 3) ^ (3 / 2 : ℝ)))) *
        (((m : ℝ) + 3) * scale ^ 2) ^ (3 / 2 : ℝ) = (r0 ^ 3 / 1024) * scale ^ 3 ∧
      (r0 / (16 * sqrt ((m : ℝ) + 3))) *
        sqrt (((m : ℝ) + 3) * scale ^ 2) = (r0 / 16) * scale := by
  have hM : 0 < (m : ℝ) + 3 := by positivity
  have hs := (sqrt_pos.mpr hM).ne'
  have hp : ((m : ℝ) + 3) ^ (3 / 2 : ℝ) ≠ 0 :=
    (rpow_pos_of_pos hM _).ne'
  have hsqrt : sqrt (((m : ℝ) + 3) * scale ^ 2) =
      sqrt ((m : ℝ) + 3) * scale := by
    rw [sqrt_mul hM.le, sqrt_sq_eq_abs, abs_of_pos hscale]
  have hpow : (((m : ℝ) + 3) * scale ^ 2) ^ (3 / 2 : ℝ) =
      ((m : ℝ) + 3) ^ (3 / 2 : ℝ) * scale ^ 3 := by
    rw [mul_rpow hM.le (sq_nonneg scale), ← rpow_natCast scale 2,
      ← rpow_mul hscale.le]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · rw [hsqrt]
    field_simp
  · rw [hpow]
    field_simp
  · rw [hsqrt]
    field_simp

section
variable (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (m : ℕ)
include hd hlam hLam

/-- A cap on a sampling cylinder of radius at least `r0` controls the entire target cylinder.
The cap premise is the local near-full conclusion, to be discharged by the density argument. -/
theorem exists_macroscopic_cap_constant (r0 : ℝ)
    (hr0 : 0 < r0) (hr01 : r0 < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (p C_A : ℝ), 1 ≤ p → ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P0 : KineticPoint d) (scale : ℝ), 0 < scale →
      ∀ O : Set (KineticPoint d), IsOpen O →
        closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ Z ∈ O, 0 ≤ u Z) →
        IsAdmissibleSupersolution A O p C_A u →
      ∀ (Q : KineticPoint d) (r ell : ℝ), r0 ≤ r →
        backwardCylinder Q r ⊆ samplingCylinder d m → 0 ≤ ell →
        (∀ Z ∈ kineticAffine (kineticAffine P0 scale Q) (scale * r) '' cap d,
          ell ≤ u Z) →
        ∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1,
          c * ell ≤ u (kineticAffine P0 scale P) := by
  let M := (m : ℝ) + 3
  have hM : 0 < M := by dsimp only [M]; positivity
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr02 : r0 ^ 2 ≤ 1 := by nlinarith only [hr0, hr01]
  have hr03 : r0 ^ 3 ≤ 1 := by
    exact (pow_le_pow_left₀ hr0.le hr01.le 3).trans_eq (by norm_num)
  obtain ⟨c, hc, hc1, hprop⟩ := propagation_dimensionless d hd lam Lam
    (r0 ^ 2 / (32 * M)) (macroscopicAcceleration m * sqrt M)
    (r0 ^ 3 / (1024 * M ^ (3 / 2 : ℝ))) (r0 / (16 * sqrt M))
    hlam hLam (by positivity) (by
      apply (div_le_one (by positivity : 0 < 32 * M)).mpr
      dsimp only [M]
      linarith only [hr02, hm])
    (by unfold macroscopicAcceleration; positivity) (by positivity) (by positivity)
  refine ⟨c, hc, hc1, ?_⟩
  intro p C_A hp A hA P0 scale hscale O hO hregion u hnonneg hu Q r ell hr hQ hell hcap
    P hP
  have hrp := hr0.trans_le hr
  let S : KineticPoint d := ⟨stackStartTime Q r, stackStartPosition Q r, Q.velocity⟩
  have hS := sampling_cap_center_mem m Q hrp hQ
  obtain ⟨x, v, _, _, _, hxP, hvP, hleft, hvc, hxd, hLip, hcorr⟩ :=
    exists_reference_corridor m S P hS hP
  obtain ⟨hTlo, hThi, _, _⟩ := reference_endpoint_bounds m S P hS hP
  let tminus := (kineticAffine P0 scale S).time
  let TP := scale ^ 2 * (P.time - S.time)
  have ht : (kineticAffine P0 scale P).time - tminus = TP := by
    dsimp only [kineticAffine, tminus, TP]
    ring
  have htminus : tminus = P0.time + scale ^ 2 * S.time := rfl
  have hTPlo : (r0 ^ 2 / 32) * scale ^ 2 ≤ TP := by
    have he := mul_le_mul_of_nonneg_left hTlo (sq_nonneg scale)
    dsimp only [TP]
    have hn : r0 ^ 2 / 32 ≤ (m : ℝ) + 1 := by linarith only [hr02, hm]
    exact (mul_le_mul_of_nonneg_right hn (sq_nonneg scale)).trans (by
      simpa only [mul_comm] using he)
  have hTPhi : TP ≤ M * scale ^ 2 := by
    exact (mul_le_mul_of_nonneg_left hThi (sq_nonneg scale)).trans_eq (mul_comm _ _)
  obtain ⟨hscT, hscH, hscX, hscV⟩ := macroscopic_propagation_scaling m r0 hscale
  let xp := physicalPathPosition P0 scale S.time x
  let vp := physicalPathVelocity P0 scale v
  have hsk := physicalPath_isSkeleton P0 hscale S.time
    (-((r0 ^ 2 / 32) * scale ^ 2)) TP hvc hxd hLip
  obtain ⟨hxend, hvend⟩ := physicalPath_endpoint P0 S P hscale.ne' x v hxP hvP
  have hcphys : corridor tminus (-((r0 ^ 2 / 32) * scale ^ 2)) TP
      ((r0 ^ 3 / 1024) * scale ^ 3) ((r0 / 16) * scale) xp vp ⊆ O := by
    apply Subset.trans _ (fun Z hZ => hregion (subset_closure hZ))
    apply Subset.trans _ (physical_corridor_subset_image P0 hscale S.time
      (P.time - S.time) x v _ hcorr)
    rw [htminus]
    apply corridor_mono
    · nlinarith only [mul_le_mul_of_nonneg_right hr02 (sq_nonneg scale), sq_nonneg scale]
    · exact le_rfl
    · nlinarith only [mul_le_mul_of_nonneg_right hr03 (pow_nonneg hscale.le 3),
        pow_nonneg hscale.le 3]
    · nlinarith only [mul_le_mul_of_nonneg_right hr01.le hscale.le, hscale]
  have hPO :=
    hregion (subset_closure ⟨P, unitCylinder_subset_reference d m hP, rfl⟩)
  have hcapInitial := macroscopic_initial_subset_cap P0 Q hscale hr0 hr x v hleft
  have hfinal := hprop (M * scale ^ 2) (mul_pos hM (sq_pos_of_pos hscale))
    p C_A hp A hA O hO tminus (kineticAffine P0 scale P) hPO
  rw [ht, neg_mul, hscT, hscH, hscX, hscV] at hfinal
  apply hfinal hTPlo hTPhi xp vp
    (by simpa only [macroscopicAcceleration] using hsk) hxend hvend hcphys
    ell hell u hnonneg hu
  intro Z hZ htZ
  apply hcap Z
  apply hcapInitial
  exact ⟨⟨hZ.1.1, sub_nonpos.mpr htZ⟩, hZ.2⟩

/-- The uniform cap comparison applies to every physical sampling subcylinder above cutoff. -/
theorem exists_physical_macroscopic_cap_constant (r0 : ℝ)
    (hr0 : 0 < r0) (hr01 : r0 < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (p C_A : ℝ), 1 ≤ p → ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P0 : KineticPoint d) (scale : ℝ), 0 < scale →
      ∀ O : Set (KineticPoint d), IsOpen O →
        closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ Z ∈ O, 0 ≤ u Z) →
        IsAdmissibleSupersolution A O p C_A u →
      ∀ (Q : KineticPoint d) (r ell : ℝ), 0 < r → r0 * scale ≤ r →
        backwardCylinder Q r ⊆
          backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale →
        0 ≤ ell → (∀ Z ∈ kineticAffine Q r '' cap d, ell ≤ u Z) →
        ∀ P ∈ backwardCylinder P0 scale, c * ell ≤ u P := by
  obtain ⟨c, hc, hc1, hmacro⟩ :=
    exists_macroscopic_cap_constant d hd lam Lam hlam hLam m r0 hr0 hr01
  refine ⟨c, hc, hc1, ?_⟩
  intro p C_A hp A hA P0 scale hscale O hO hregion u hnonneg hu Q r ell hr hbig hsub
    hell hcap P hP
  let Qref := kineticAffineInverse P0 scale Q
  let Pref := kineticAffineInverse P0 scale P
  have hrref := (le_div_iff₀ hscale).mpr hbig
  have hsubref := physical_sampling_subcylinder P0 Q hscale hr m hsub
  have hPref : Pref ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
    apply (kineticAffine_mem_cylinder P0 Pref hscale).mp
    simpa only [Pref, kineticAffine_apply_inverse P0 hscale.ne'] using hP
  have hcapref : ∀ Z ∈ kineticAffine (kineticAffine P0 scale Qref) (scale * (r / scale)) ''
      cap d, ell ≤ u Z := by
    simpa only [Qref, kineticAffine_apply_inverse P0 hscale.ne',
      mul_div_cancel₀ r hscale.ne'] using hcap
  have hbound := hmacro p C_A hp A hA P0 scale hscale O hO hregion u hnonneg hu
    Qref (r / scale) ell hrref hsubref hell hcapref Pref hPref
  simpa only [Pref, kineticAffine_apply_inverse P0 hscale.ne'] using hbound

/-- A common dimensionless propagation constant works for every physical cap-to-stack path. -/
theorem exists_stack_positivity_constant :
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      ∀ (p C_A : ℝ), 1 ≤ p → ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P0 : KineticPoint d) (r ell : ℝ), 0 < r → 0 ≤ ell →
      ∀ O : Set (KineticPoint d), IsOpen O →
        closure (kineticAffine P0 r '' stackComparisonRegion d m) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (∀ Z ∈ kineticAffine P0 r '' cap d, (3 / 4 : ℝ) * ell ≤ u Z) →
        ∀ P ∈ forwardStack P0 r m, delta * ell ≤ u P := by
  let M := (m : ℝ) + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hacc : 0 < stackAcceleration m := by unfold stackAcceleration; positivity
  obtain ⟨c, hc, hc1, hprop⟩ := propagation_dimensionless d hd lam Lam
    (1 / (32 * M)) (stackAcceleration m * sqrt M)
    (1 / (1024 * M ^ (3 / 2 : ℝ))) (1 / (16 * sqrt M))
    hlam hLam (by positivity) (by
      apply (div_le_one (by positivity : 0 < 32 * M)).mpr
      dsimp only [M]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith only [hm]) (by positivity) (by positivity) (by positivity)
  refine ⟨(3 / 4 : ℝ) * c, by positivity, by linarith only [hc1], ?_⟩
  intro p C_A hp A hA P0 r ell hr hell O hO hregion u hnonneg hu hcap P hP
  obtain ⟨x, v, hsk, _, _, hxP, hvP, hTlo, hThi, hcapCorr, hfullCorr⟩ :=
    exists_stack_corridors P0 P hr m hP
  obtain ⟨hscaleTime, hscaleH, hscaleX, hscaleV⟩ := stack_propagation_scaling m hr
  have hT1 := mul_pos hM (sq_pos_of_pos hr)
  have hPO : P ∈ O := by
    have hpoint : P ∈ corridor (stackStartTime P0 r) (-(r ^ 2 / 32))
        (P.time - stackStartTime P0 r) (r ^ 3 / (2 * 8 ^ 3)) (r / 16) x v := by
      refine ⟨⟨by linarith only [hTlo, sq_pos_of_pos hr], le_rfl⟩, ?_, ?_⟩
      · rw [hxP, sub_self]
        norm_num [vecEuclideanNorm, vecNormSq, vecDot]
        positivity
      · rw [hvP, sub_self]
        norm_num [vecEuclideanNorm, vecNormSq, vecDot]
        positivity
    exact hregion (subset_closure (hfullCorr hpoint))
  have hprop' := hprop (M * r ^ 2) hT1 p C_A hp A hA O hO
    (stackStartTime P0 r) P hPO
  rw [neg_mul, hscaleTime, hscaleH, hscaleX, hscaleV] at hprop'
  have htlo : r ^ 2 / 32 ≤ P.time - stackStartTime P0 r := by
    linarith only [hTlo, sq_pos_of_pos hr]
  have hbound := hprop' htlo hThi x v (by simpa only [stackAcceleration] using hsk) hxP hvP
    (fun Q hQ => hregion (subset_closure (hfullCorr hQ))) ((3 / 4 : ℝ) * ell)
    (mul_nonneg (by norm_num) hell) u hnonneg hu
    (fun Q hQ ht => hcap Q (hcapCorr ⟨⟨hQ.1.1, sub_nonpos.mpr ht⟩, hQ.2⟩))
  convert hbound using 1
  ring

end

section
variable (hd : 1 ≤ d) (lam Lam p C_A : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p)
include hd hlam hLam hp

/-- The same near-full threshold determines the contractive height and both positivity steps.
The gain `c` is the dimension-only gain supplied by the internally proved ink-spots theorem. -/
theorem exists_joint_growth_parameters
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ (eta : ℝ) (m : ℕ) (delta eps : ℝ),
      0 < eta ∧ eta < 1 ∧ 0 < m ∧
      0 < (((m : ℝ) + 1) / (m : ℝ)) * (1 - c * eta) ∧
      (((m : ℝ) + 1) / (m : ℝ)) * (1 - c * eta) < 1 ∧
      0 < delta ∧ delta < 1 ∧ 0 < eps ∧ eps < 1 ∧
      kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps ''
        referenceRegion d m (referenceBound m) ⊆
          backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
      closure (kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps '' samplingCylinder d m) ⊆
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
      (∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
        ∀ (P0 : KineticPoint d) (r ell : ℝ), 0 < r → 0 ≤ ell →
        ∀ O : Set (KineticPoint d), IsOpen O → closure (backwardCylinder P0 r) ⊆ O →
        ∀ u : KineticPoint d → ℝ, (∀ Z ∈ O, 0 ≤ u Z) →
          IsAdmissibleSupersolution A O p C_A u →
          (1 - eta) * (volume (backwardCylinder P0 r)).toReal ≤
            (volume ({Z | ell ≤ u Z} ∩ backwardCylinder P0 r)).toReal →
          ∀ Z ∈ kineticAffine P0 r '' cap d, (3 / 4 : ℝ) * ell ≤ u Z) ∧
      (∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
        ∀ (P0 : KineticPoint d) (r ell : ℝ), 0 < r → 0 ≤ ell →
        ∀ O : Set (KineticPoint d), IsOpen O →
          closure (kineticAffine P0 r '' stackComparisonRegion d m) ⊆ O →
        ∀ u : KineticPoint d → ℝ, (∀ Z ∈ O, 0 ≤ u Z) →
          IsAdmissibleSupersolution A O p C_A u →
          (1 - eta) * (volume (backwardCylinder P0 r)).toReal ≤
            (volume ({Z | ell ≤ u Z} ∩ backwardCylinder P0 r)).toReal →
          ∀ Z ∈ forwardStack P0 r m, delta * ell ≤ u Z) := by
  obtain ⟨eta, heta, heta1, hnear⟩ := near_full_threshold d hd Lam p C_A hp
  obtain ⟨m, hm, ha, ha1⟩ := exists_contractive_stack_height hc hc1 heta heta1
  obtain ⟨delta, hdelta, hdelta1, hstack⟩ :=
    exists_stack_positivity_constant d hd lam Lam hlam hLam m
  obtain ⟨eps, heps, heps1, _, _, _, _, hscaled, hsigma⟩ := exists_reference_geometry d m
  refine ⟨eta, m, delta, eps, heta, heta1, hm, ha, ha1, hdelta, hdelta1,
    heps, heps1, hscaled, hsigma, hnear lam hlam hLam, ?_⟩
  intro A hA P0 r ell hr hell O hO hregion u hnonneg hu hdensity
  have hQO : closure (backwardCylinder P0 r) ⊆ O := by
    apply (closure_mono ?_).trans hregion
    rw [← kineticAffine_image_unitCylinder P0 hr]
    apply image_mono
    exact subset_closure.trans (stackComparisonRegion_geometry d m).2.2.1
  exact hstack p C_A hp A hA P0 r ell hr hell O hO hregion u hnonneg hu
    (hnear lam hlam hLam A hA P0 r ell hr hell O hO hQO u hnonneg hu hdensity)

/-- All-density growth with coefficient conditions grouped only by their literal abbreviation. -/
theorem exists_growth_parameters :
    ∃ theta : ℝ, 0 < theta ∧ theta < 1 ∧
      ∃ (Psigma : KineticPoint d) (rsigma : ℝ), 0 < rsigma ∧
        closure (backwardCylinder Psigma rsigma) ⊆
          backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
        ∀ beta : ℝ, 0 < beta → beta ≤ 1 → ∃ kappa : ℝ, 0 < kappa ∧
          ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
          ∀ (P0 : KineticPoint d) (R : ℝ), 0 < R →
          ∀ O : Set (KineticPoint d), IsOpen O → closure (backwardCylinder P0 R) ⊆ O →
          ∀ u : KineticPoint d → ℝ, (∀ P ∈ O, 0 ≤ u P) →
            IsAdmissibleSupersolution A O p C_A u →
            beta * (volume (kineticAffine P0 R '' backwardCylinder Psigma rsigma)).toReal ≤
              (volume ({P | 1 ≤ u P} ∩
                kineticAffine P0 R '' backwardCylinder Psigma rsigma)).toReal →
            ∀ P ∈ backwardCylinder P0 (theta * R), kappa ≤ u P := by
  obtain ⟨c, C, hc, hc1, hC, hink⟩ := exists_affine_ink_spots_constants d hd
  obtain ⟨eta, m, delta, eps, heta, heta1, hm, ha, ha1, hdelt, hdelt1,
    heps, heps1, hscaled, hsigma, hnear, hstack⟩ :=
    exists_joint_growth_parameters d hd lam Lam p C_A hlam hLam hp c hc hc1
  let a := (((m : ℝ) + 1) / (m : ℝ)) * (1 - c * eta)
  let V := (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (volume_cylinder_pos_ne_top _ zero_lt_one).1.ne'
    (volume_cylinder_pos_ne_top _ zero_lt_one).2
  refine ⟨eps, heps, heps1,
    kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps (samplingCenter d m),
    eps, heps, ?_, ?_⟩
  · rw [← physical_sampling_image _ heps m]
    exact hsigma
  intro beta hbeta _hbeta1
  obtain ⟨N, hN, _, r0, hr0, hr01, herror⟩ :=
    exists_density_leakage_choice ha ha1 heta1 hbeta hC hV m hm
  obtain ⟨cmac, hcmac, _, hmacro⟩ :=
    exists_physical_macroscopic_cap_constant d hd lam Lam hlam hLam m r0 hr0 hr01
  let kappa := (3 / 4 : ℝ) * cmac * delta ^ N
  refine ⟨kappa, by dsimp only [kappa]; positivity, ?_⟩
  intro A hA P0 R hR O hO hdomain u hnonneg hu hdensity
  let scale := R * eps
  have hscale : 0 < scale := mul_pos hR heps
  let G := kineticAffine P0 scale '' referenceRegion d m (referenceBound m)
  let S := kineticAffine P0 scale (samplingCenter d m)
  let Sigma := backwardCylinder S scale
  have hGO :=
    buffered_reference_preserves_domain P0 hR m hscaled O hdomain
  have hSigmaO : closure Sigma ⊆ O :=
    (physical_sampling_closure_subset P0 hscale m).trans hGO
  have hSigmaG : Sigma ⊆ G := by
    dsimp only [Sigma, S]
    rw [← physical_sampling_image P0 hscale m]
    exact image_mono (subset_closure.trans
      (sampling_closure_subset_reference d m (referenceBound_large m)))
  have hGb := isBounded_kineticAffine_image P0 scale
    (isBounded_referenceRegion d m (by linarith only [referenceBound_large m]))
  have hGopen := (kineticAffineHomeomorph P0 scale hscale.ne').isOpenMap _
    (isOpen_referenceRegion d m (referenceBound m))
  have hSigmab :=
    (isCompact_closure_backwardCylinder S scale hscale).isBounded.subset subset_closure
  have hSigmaMeas : MeasurableSet Sigma := (isOpen_cylinder S scale).measurableSet
  let E := fun j : ℕ => {P | delta ^ j ≤ u P} ∩ Sigma
  let F := fun j : ℕ => {P | delta ^ (j + 1) ≤ u P} ∩ G
  have hEMeas (j : ℕ) : MeasurableSet (E j) := measurableSet_superlevel_inter hO
    hSigmaMeas (subset_closure.trans hSigmaO) hu.1 _
  have hFMeas (j : ℕ) : MeasurableSet (F j) := measurableSet_superlevel_inter hO
    hGopen.measurableSet (subset_closure.trans hGO) hu.1 _
  have hEb (j : ℕ) : Bornology.IsBounded (E j) :=
    superlevel_inter_isBounded hSigmab u _
  have hFb (j : ℕ) : Bornology.IsBounded (F j) :=
    superlevel_inter_isBounded hGb u _
  have hdown (j : ℕ) : delta ^ (j + 1) ≤ delta ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hdelt.le j) hdelt1.le
  have hEF (j : ℕ) : E j ⊆ F j ∩ Sigma := by
    intro P hP
    exact ⟨⟨(hdown j).trans hP.1, hSigmaG hP.2⟩, hP.2⟩
  have hFQ (j : ℕ) : F j ∩ Sigma = E (j + 1) := by
    ext P
    constructor
    · intro hP; exact ⟨hP.1.1, hP.2⟩
    · intro hP; exact ⟨⟨hP.1, hSigmaG hP.2⟩, hP.2⟩
  have hlocalLevel (j : ℕ) (Q : KineticPoint d) (r : ℝ)
      (hsub : backwardCylinder Q r ⊆ Sigma) :
      E j ∩ backwardCylinder Q r = {Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r := by
    ext Z
    constructor
    · intro hZ; exact ⟨hZ.1.1, hZ.2⟩
    · intro hZ; exact ⟨⟨hZ.1, hsub hZ.2⟩, hZ.2⟩
  have hmacDensity (j : ℕ) (Q : KineticPoint d) (r : ℝ) (hr : 0 < r)
      (hsub : backwardCylinder Q r ⊆ Sigma) (hbig : r0 * scale ≤ r)
      (hden : (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
        (volume ({Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r)).toReal) :
      ∀ Z ∈ backwardCylinder P0 scale, (3 / 4 : ℝ) * cmac * delta ^ j ≤ u Z := by
    have hQO : closure (backwardCylinder Q r) ⊆ O := (closure_mono hsub).trans hSigmaO
    have hcap := hnear A hA Q r (delta ^ j) hr (pow_nonneg hdelt.le j)
      O hO hQO u hnonneg hu hden
    have hb := hmacro p C_A hp A hA P0 scale hscale O hO hGO u hnonneg hu
      Q r ((3 / 4 : ℝ) * delta ^ j) hr hbig hsub (by positivity) hcap
    intro Z hZ
    convert hb Z hZ using 1
    ring
  have hSigmaVol : (volume Sigma).toReal = scale ^ (4 * d + 2) * V := by
    dsimp only [Sigma]
    rw [← kineticAffine_image_unitCylinder S hscale, volume_affine_image_toReal S hscale]
  have hSigmaVolPos : 0 < (volume Sigma).toReal := by rw [hSigmaVol]; positivity
  have hphysicalSigma : kineticAffine P0 R ''
      backwardCylinder
        (kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps (samplingCenter d m)) eps = Sigma := by
    rw [← physical_sampling_image _ heps m]
    rw [image_image]
    have hc0 : kineticAffine P0 R ∘ kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps =
        kineticAffine P0 scale := by
      rw [kineticAffine_comp]
      congr 1
      ext i <;> simp [kineticAffine]
    rw [← Function.comp_def, hc0, physical_sampling_image P0 hscale m]
  rw [hphysicalSigma] at hdensity
  have htarget : backwardCylinder P0 (eps * R) = backwardCylinder P0 scale := by
    dsimp only [scale]
    rw [mul_comm eps R]
  rw [htarget]
  by_cases hmac : ∃ j : ℕ, j < N ∧ ∃ (Q : KineticPoint d) (r : ℝ),
      0 < r ∧ backwardCylinder Q r ⊆ Sigma ∧ r0 * scale ≤ r ∧
      (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
        (volume ({Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r)).toReal
  · obtain ⟨j, hj, Q, r, hr, hsub, hbig, hden⟩ := hmac
    have hpow :=
      pow_le_pow_of_le_one hdelt.le hdelt1.le hj.le
    intro Z hZ
    exact (mul_le_mul_of_nonneg_left hpow (by positivity :
      0 ≤ (3 / 4 : ℝ) * cmac)).trans (hmacDensity j Q r hr hsub hbig hden Z hZ)
  let e := fun j : ℕ => (volume (E j)).toReal / (volume Sigma).toReal
  let L0 := C * (m : ℝ) * r0 ^ 2 / V
  have hzero : beta ≤ e 0 := by
    apply (le_div_iff₀ hSigmaVolPos).mpr
    simpa only [E, pow_zero] using hdensity
  have hstep (j : ℕ) (hj : j < N) : e j ≤ a * (e (j + 1) + L0) := by
    have hcriterion (Q : KineticPoint d) (r : ℝ) (hr : 0 < r)
        (hsub : backwardCylinder Q r ⊆ Sigma)
        (hden : (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
          (volume (E j ∩ backwardCylinder Q r)).toReal) :
        r < r0 * scale ∧ forwardStack Q r m ⊆ F j := by
      rw [hlocalLevel j Q r hsub] at hden
      have hsmall : r < r0 * scale := by
        by_contra hs
        exact hmac ⟨j, hj, Q, r, hr, hsub, le_of_not_gt hs, hden⟩
      refine ⟨hsmall, ?_⟩
      have hcomp := physical_sampling_comparison_image_subset P0 Q hscale hr m hsub
      have hcompO := (closure_mono hcomp).trans hGO
      have hvis := hstack A hA Q r (delta ^ j) hr (pow_nonneg hdelt.le j)
        O hO hcompO u hnonneg hu hden
      intro Z hZ
      exact ⟨by simpa only [mem_ofPred_eq, pow_succ, mul_comm delta] using hvis Z hZ,
        hcomp (forwardStack_subset_comparison Q hr m hZ)⟩
    have hb := hink m hm eta r0 heta heta1 hr0 hr01 S scale hscale
      (E j) (F j) (hEb j) (hFb j) (hEMeas j) (hFMeas j) (hEF j) hcriterion
    rw [hFQ j] at hb
    apply (div_le_iff₀ hSigmaVolPos).mpr
    have heq : a * (e (j + 1) + L0) * (volume Sigma).toReal =
        a * ((volume (E (j + 1))).toReal + scale ^ (4 * d + 2) * C * (m : ℝ) * r0 ^ 2) := by
      dsimp only [e, L0]
      rw [hSigmaVol]
      field_simp
    rw [heq]
    exact hb
  have hterminal := density_ladder_numeric ha e N hzero hstep
  have hterminalDense : 1 - eta < e N := by linarith only [hterminal, herror]
  have hdenSigma :=
    (le_div_iff₀ hSigmaVolPos).mp hterminalDense.le
  have hbigSigma :=
    (mul_le_mul_of_nonneg_right hr01.le hscale.le).trans_eq (one_mul scale)
  exact hmacDensity N S scale hscale Subset.rfl hbigSigma hdenSigma

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
