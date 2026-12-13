module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.MacroscopicPropagationPhysical
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.NearFullThreshold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # Contractive integer height from the ink-spots gain

The scalar c is the dimension-only gain supplied by the ink-spots theorem.
This is a purely arithmetic module.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth

section
variable {c eta : ℝ} (hc : 0 < c) (hc1 : c < 1) (heta : 0 < eta) (heta1 : eta < 1)
include hc hc1 heta heta1

/-- Positive gain and threshold make the density factor strictly between zero and one. -/
theorem density_factor_pos_lt_one : 0 < 1-c*eta ∧ 1-c*eta < 1 := by
  constructor <;> nlinarith

end

open Set

/-! # Uniform propagation from the source cap to an entire forward stack -/

/-- A common dimensionless propagation constant works for every physical cap-to-stack path. -/
theorem exists_stack_positivity_constant d (hd : 1 ≤ d) lam Lam
    (hlam : 0 < lam) (hLam : lam ≤ Lam) m :
    ∃ delta, 0 < delta ∧ delta < 1 ∧
      ∀ p C_A, 1 ≤ p → ∀ A, FullElliptic lam Lam A →
      ∀ P0 r ell, 0 < r → 0 ≤ ell →
      ∀ O, IsOpen O →
        closure (kineticAffine P0 r '' stackComparisonRegion d m) ⊆ O →
      ∀ u, (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (∀ Z ∈ kineticAffine P0 r '' cap d, (3 / 4) * ell ≤ u Z) →
        ∀ P ∈ forwardStack P0 r m, delta * ell ≤ u P := by
  let M := (m : ℝ) + 1
  have hacc : 0 < stackAcceleration m := by unfold stackAcceleration; positivity
  obtain ⟨c, hc, hc1, hprop⟩ := propagation_dimensionless d hd lam Lam
    (1 / (32 * M)) (stackAcceleration m * Real.sqrt M)
    (1 / (1024 * M ^ (3 / 2 : ℝ))) (1 / (16 * Real.sqrt M))
    hlam hLam (by positivity) (by
      bound) (by positivity) (by positivity) (by positivity)
  refine ⟨(3 / 4 : ℝ) * c, by positivity, by linarith only [hc1], ?_⟩
  intro p C_A hp A hA P0 r ell hr hell O hO hregion u hnonneg hu hcap P hP
  obtain ⟨x, v, hsk, _, _, hxP, hvP, hTlo, hThi, hcapCorr, hfullCorr⟩ :=
    exists_stack_corridors P0 P hr m hP
  have hM : 0 < (m : ℝ) + 1 := by positivity
  have hsqrt : Real.sqrt (((m : ℝ) + 1) * r ^ 2) =
      Real.sqrt (m + 1) * r := by
    rw [Real.sqrt_mul hM.le, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hpow : (((m : ℝ) + 1) * r ^ 2) ^ (3 / 2 : ℝ) =
      ((m : ℝ) + 1) ^ (3 / 2 : ℝ) * r ^ 3 := by
    rw [Real.mul_rpow hM.le (sq_nonneg r), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]
    norm_num
  have hscaleTime : (1 / (32 * (m + 1))) * (((m : ℝ) + 1) * r ^ 2) = r ^ 2 / 32 := by
    field_simp
  have hscaleH : (stackAcceleration m * Real.sqrt (m + 1)) / Real.sqrt ((m + 1) * r ^ 2) = stackAcceleration m / r := by
    rw [hsqrt]
    field_simp
  have hscaleX : (1 / (1024 * ((m + 1) ^ (3 / 2 : ℝ)))) * ((m + 1) * r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 / (2 * 8 ^ 3) := by
    rw [hpow]
    norm_num
    field_simp
  have hscaleV : (1 / (16 * Real.sqrt (m + 1))) * Real.sqrt ((m + 1) * r ^ 2) = r / 16 := by
    rw [hsqrt]
    field_simp
  have hprop' := hprop (M * r ^ 2) (mul_pos (by positivity) (sq_pos_of_pos hr)) p C_A hp A hA O hO
    (stackStartTime P0 r) P (by
      refine hregion (subset_closure (hfullCorr ?_))
      refine ⟨⟨by linarith only [hTlo, sq_pos_of_pos hr], le_rfl⟩, ?_, ?_⟩
      · rw [hxP, sub_self]
        norm_num [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]
        positivity
      · rw [hvP, sub_self]
        norm_num [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]
        positivity)
  rw [neg_mul, hscaleTime, hscaleH, hscaleX, hscaleV] at hprop'
  have hbound := hprop' (by
    linarith only [hTlo, sq_pos_of_pos hr]) hThi x v (hsk) hxP hvP
    (fun Q hQ => hregion (subset_closure (hfullCorr hQ))) ((3 / 4 : ℝ) * ell)
    (mul_nonneg (by norm_num) hell) u hnonneg hu
    (fun Q hQ ht => hcap Q (hcapCorr ⟨⟨hQ.1.1, sub_nonpos.mpr ht⟩, hQ.2⟩))
  convert hbound using 1
  ring

open MeasureTheory

/-! # Coherent choices of near-full threshold, stack height, positivity and reference scale -/

/-- The same near-full threshold determines the contractive height and both positivity steps.
The gain `c` is the dimension-only gain supplied by the internally proved ink-spots theorem. -/
theorem exists_joint_growth_parameters d (hd : 1 ≤ d) lam Lam p C_A
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p)
    c (hc : 0 < c) (hc1 : c < 1) :
    ∃ (eta : ℝ) (m : ℕ) (delta eps : ℝ),
      0 < eta ∧ eta < 1 ∧ 0 < m ∧
      0 < ((m + 1) / m) * (1 - c * eta) ∧
      ((m + 1) / m) * (1 - c * eta) < 1 ∧
      0 < delta ∧ delta < 1 ∧ 0 < eps ∧ eps < 1 ∧
      kineticAffine ⟨0, 0, 0⟩ eps ''
        referenceRegion d m (referenceBound m) ⊆
          backwardCylinder ⟨0, 0, 0⟩ 1 ∧
      closure (kineticAffine ⟨0, 0, 0⟩ eps '' samplingCylinder d m) ⊆
        backwardCylinder ⟨0, 0, 0⟩ 1 ∧
      (∀ A, FullElliptic lam Lam A →
        ∀ P0 r ell, 0 < r → 0 ≤ ell →
        ∀ O, IsOpen O → closure (backwardCylinder P0 r) ⊆ O →
        ∀ u, (∀ Z ∈ O, 0 ≤ u Z) →
          IsAdmissibleSupersolution A O p C_A u →
          (1 - eta) * (volume (backwardCylinder P0 r)).toReal ≤
            (volume ({Z | ell ≤ u Z} ∩ backwardCylinder P0 r)).toReal →
          ∀ Z ∈ kineticAffine P0 r '' cap d, (3 / 4) * ell ≤ u Z) ∧
      (∀ A, FullElliptic lam Lam A →
        ∀ P0 r ell, 0 < r → 0 ≤ ell →
        ∀ O, IsOpen O →
          closure (kineticAffine P0 r '' stackComparisonRegion d m) ⊆ O →
        ∀ u, (∀ Z ∈ O, 0 ≤ u Z) →
          IsAdmissibleSupersolution A O p C_A u →
          (1 - eta) * (volume (backwardCylinder P0 r)).toReal ≤
            (volume ({Z | ell ≤ u Z} ∩ backwardCylinder P0 r)).toReal →
          ∀ Z ∈ forwardStack P0 r m, delta * ell ≤ u Z) := by
  obtain ⟨C, hC⟩ :
    ∃ C₁, ∀ lam, 0 < lam → lam ≤ Lam →
    ∀ A, FullElliptic lam Lam A →
    ∀ P₀ R ell eta,
      0 < R → 0 ≤ ell → 0 < eta → eta < 1 →
    ∀ O, IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
    ∀ u, (∀ P ∈ O, 0 ≤ u P) →
      IsAdmissibleSupersolution A O p C_A u →
      (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
        (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
    ∀ P ∈ kineticAffine P₀ R '' cap d, (1 - C₁ * eta ^ (1 / p)) * ell ≤ u P := by
    cases d with
    | zero => omega
    | succ n =>
      obtain ⟨C₁, _, hC₁⟩ := near_full_with_nonneg_constant (n + 1) Lam p C_A hp
      exact ⟨C₁, hC₁⟩
  let B := max C 0
  let delta := 1 / (4 * (B + 1))
  let eta := min (1 / 2 : ℝ) (delta ^ p)
  have hB : 0 ≤ B := le_max_right _ _
  have hden : 0 < 4 * (B + 1) := by positivity
  have hdelta : 0 < delta := one_div_pos.mpr hden
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have heta : 0 < eta := lt_min (by norm_num) (Real.rpow_pos_of_pos hdelta _)
  have heta1 : eta < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hnear : ∀ lam, 0 < lam → lam ≤ Lam → ∀ A, FullElliptic lam Lam A → ∀ P₀ R ell, 0 < R → 0 ≤ ell → ∀ O, IsOpen O → closure (backwardCylinder P₀ R) ⊆ O → ∀ u, (∀ P ∈ O, 0 ≤ u P) → IsAdmissibleSupersolution A O p C_A u → (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤ (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal → ∀ P ∈ kineticAffine P₀ R '' cap d, (3 / 4) * ell ≤ u P := by
    intro lam hlam hLam A hA P₀ R ell hR hell O hO hQO u hu0 hu hdensity P hP
    exact (mul_le_mul_of_nonneg_right (by linarith only [((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heta.le _)).trans
      ((mul_le_mul_of_nonneg_left (by
        calc
          _ ≤ (delta ^ p) ^ (1 / p) := Real.rpow_le_rpow heta.le
            (min_le_right _ _) (one_div_nonneg.mpr hp0.le)
          _ = delta := by rw [← Real.rpow_mul hdelta.le]; simp [hp0.ne']) hB).trans (by
        change _ ≤ 1 / 4
        rw [mul_one_div, div_le_iff₀ hden]
        linarith only [hB])))]) hell).trans
      (hC lam hlam hLam A hA P₀ R ell eta hR hell heta heta1 O hO hQO u hu0 hu hdensity P hP)
  obtain ⟨m, hm, ha, ha1⟩ : ∃ m : ℕ, 0 < m ∧ 0 < ((m+1)/(m : ℝ))*(1-c*eta) ∧ ((m+1)/m)*(1-c*eta) < 1 := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((1-c*eta)/(c*eta))
    have hce := mul_pos hc heta
    have hf := density_factor_pos_lt_one hc hc1 heta heta1
    have hmpos := (div_pos hf.1 hce).trans hm
    refine ⟨m, (by exact_mod_cast hmpos), mul_pos (div_pos (by linarith) hmpos) hf.1, ?_⟩
    have hmul := (div_lt_iff₀ hce).mp hm
    have heq : (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) =
        (((m : ℝ)+1)*(1-c*eta))/(m : ℝ) := by ring
    rw [heq]
    apply (div_lt_iff₀ hmpos).mpr
    nlinarith
  obtain ⟨delta, hdelta, hdelta1, hstack⟩ :=
    exists_stack_positivity_constant d hd lam Lam hlam hLam m
  have hL := referenceBound_large m
  obtain ⟨eps, heps, heps1, hscaled⟩ := exists_buffered_reference_scale d m
    (lt_trans (by norm_num) hL)
  have hsigma := sampling_closure_subset_reference d m hL
  refine ⟨eta, m, delta, eps, heta, heta1, hm, ha, ha1, hdelta, hdelta1,
    heps, heps1, hscaled, (by
      let e := kineticAffineHomeomorph (⟨0, 0, 0⟩ : KineticPoint d) eps heps.ne'
      change closure (e '' samplingCylinder d m) ⊆ _
      rw [← e.image_closure]
      exact (image_mono hsigma).trans hscaled), hnear lam hlam hLam, ?_⟩
  intro A hA P0 r ell hr hell O hO hregion u hnonneg hu hdensity
  refine hstack p C_A hp A hA P0 r ell hr hell O hO hregion u hnonneg hu
    (hnear lam hlam hLam A hA P0 r ell hr hell O hO ?_ u hnonneg hu hdensity)
  apply (closure_mono ?_).trans hregion
  rw [← kineticAffine_image_unitCylinder P0 hr]
  apply image_mono
  exact subset_closure.trans (stackComparisonRegion_geometry d m).2.2.1

open scoped BigOperators

/-! # Exact scalar induction and leakage choice for the source density ladder -/

/-- The power sum has the shifted recurrence used in the density ladder. -/
theorem ladder_power_sum_succ (q : ℝ) n :
    (∑ k ∈ Finset.range (n + 1), q ^ k) =
      q * (∑ k ∈ Finset.range n, q ^ k) + 1 := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ, pow_zero]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Fixing N first allows the source leakage radius to be chosen strictly positive and small. -/
theorem exists_density_leakage_choice {a eta beta C V} (ha : 0 < a) (ha1 : a < 1)
    (_heta1 : eta < 1) (hbeta : 0 < beta) (hC : 0 < C) (hV : 0 < V)
    (m : ℕ) (hm : 0 < m) :
    ∃ N, 1 ≤ N ∧ a⁻¹ ^ N * beta > 1 - eta ∧
      ∃ r0, 0 < r0 ∧ r0 < 1 ∧
        (C * (m : ℝ) * r0 ^ 2 / V) * (∑ k ∈ Finset.range N, a⁻¹ ^ k) <
          a⁻¹ ^ N * beta - (1 - eta) := by
  have hq := (one_lt_inv₀ ha).mpr ha1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 - eta) / beta) hq
  let N := n + 1
  have hbig := (div_lt_iff₀ hbeta).mp (hn.trans_le (pow_le_pow_right₀ hq.le (Nat.le_succ n)))
  let S := ∑ k ∈ Finset.range N, a⁻¹ ^ k
  let D := C * m / V * S
  have hD : 0 < D := mul_pos (div_pos (mul_pos hC (Nat.cast_pos.mpr hm)) hV)
    (Finset.sum_pos (fun k _ => pow_pos (inv_pos.mpr ha) k)
      (Finset.nonempty_range_iff.mpr (by omega)))
  let gap := a⁻¹ ^ N * beta - (1 - eta)
  have hgap : 0 < gap := sub_pos.mpr hbig
  let r0 := min (1 / 2) (Real.sqrt (gap / (2 * D)))
  have hr0 : 0 < r0 := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hrsq : r0 ^ 2 ≤ gap / (2 * D) := by
    have he := (sq_le_sq₀ hr0.le (Real.sqrt_nonneg _)).mpr (min_le_right _ _)
    rwa [Real.sq_sqrt (by positivity : 0 ≤ gap / (2 * D))] at he
  have hhalf : D * r0 ^ 2 ≤ gap / 2 := by
    apply (mul_le_mul_of_nonneg_left hrsq hD.le).trans_eq
    field_simp
  refine ⟨N, by omega, hbig, r0, hr0, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have heq : C * m * r0 ^ 2 / V * S = D * r0 ^ 2 := by ring
  rw [heq]
  exact hhalf.trans_lt (by linarith only [hgap])

open Covering

/-! # All-density positivity from the proved ink-spots and macroscopic comparisons -/

/-- All-density growth with coefficient conditions grouped only by their literal abbreviation. -/
theorem exists_growth_parameters d (hd : 1 ≤ d) lam Lam p C_A
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ theta, 0 < theta ∧ theta < 1 ∧
      ∃ (Psigma : KineticPoint d) (rsigma : ℝ), 0 < rsigma ∧
        closure (backwardCylinder Psigma rsigma) ⊆
          backwardCylinder ⟨0, 0, 0⟩ 1 ∧
        ∀ beta, 0 < beta → beta ≤ 1 → ∃ kappa, 0 < kappa ∧
          ∀ A, FullElliptic lam Lam A →
          ∀ P0 R, 0 < R →
          ∀ O, IsOpen O → closure (backwardCylinder P0 R) ⊆ O →
          ∀ u, (∀ P ∈ O, 0 ≤ u P) →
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
    kineticAffine ⟨0, 0, 0⟩ eps (samplingCenter d m),
    eps, heps, ?_, ?_⟩
  · rw [← physical_sampling_image _ heps m]
    exact hsigma
  intro beta hbeta _hbeta1
  obtain ⟨N, hN, _, r0, hr0, hr01, herror⟩ :=
    exists_density_leakage_choice ha ha1 heta1 hbeta hC hV m hm
  obtain ⟨cmac, hcmac, _, hmacro⟩ :=
    exists_physical_macroscopic_cap_constant d hd lam Lam hlam hLam m r0 hr0 hr01
  let kappa := (3 / 4 : ℝ) * cmac * delta ^ N
  refine ⟨kappa, by positivity, ?_⟩
  intro A hA P0 R hR O hO hdomain u hnonneg hu hdensity
  let scale := R * eps
  have hscale : 0 < scale := mul_pos hR heps
  let G := kineticAffine P0 scale '' referenceRegion d m (referenceBound m)
  let S := kineticAffine P0 scale (samplingCenter d m)
  let Sigma := backwardCylinder S scale
  have hGO : closure G ⊆ O := by
    apply (closure_mono ?_).trans hdomain
    rw [← kineticAffine_image_unitCylinder P0 hR]
    rintro _ ⟨P, hP, rfl⟩
    have hcomp := congrFun (kineticAffine_comp P0 ⟨0, 0, 0⟩ R eps) P
    have hzero : kineticAffine P0 R ⟨0, 0, 0⟩ = P0 := by
      simp [kineticAffine]
    rw [hzero] at hcomp
    exact ⟨kineticAffine ⟨0, 0, 0⟩ eps P, hscaled ⟨P, hP, rfl⟩, hcomp⟩
  have hSigmaO :=
    (show closure (backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale) ⊆ closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) from by
        rw [← physical_sampling_image P0 hscale m]
        apply closure_mono
        apply image_mono
        exact subset_closure.trans (sampling_closure_subset_reference d m (referenceBound_large m))).trans hGO
  have hSigmaG : Sigma ⊆ G := by
    dsimp [Sigma, S]
    rw [← physical_sampling_image P0 hscale m]
    exact image_mono (subset_closure.trans
      (sampling_closure_subset_reference d m (referenceBound_large m)))
  have hGb : Bornology.IsBounded G := by
    have hE := isBounded_referenceRegion d m (by linarith only [referenceBound_large m])
    obtain ⟨K, hK, hEK⟩ := bounded_kinetic_compact_envelope hE
    exact (hK.image (continuous_kineticAffine P0 scale)).isBounded.subset (image_mono hEK)
  have hGopen : IsOpen G := (kineticAffineHomeomorph P0 scale hscale.ne').isOpenMap _
    (isOpen_referenceRegion d m (referenceBound m))
  have hSigmab : Bornology.IsBounded Sigma :=
    (isCompact_closure_backwardCylinder S scale hscale).isBounded.subset subset_closure
  have hSigmaMeas : MeasurableSet Sigma := (isOpen_cylinder S scale).measurableSet
  let E := fun j : ℕ => {P | delta ^ j ≤ u P} ∩ Sigma
  let F := fun j : ℕ => {P | delta ^ (j + 1) ≤ u P} ∩ G
  have hEMeas j : MeasurableSet (E j) := measurableSet_superlevel_inter hO
    hSigmaMeas (subset_closure.trans hSigmaO) hu.1 _
  have hFMeas j : MeasurableSet (F j) := measurableSet_superlevel_inter hO
    hGopen.measurableSet (subset_closure.trans hGO) hu.1 _
  have hEb j : Bornology.IsBounded (E j) :=
    superlevel_inter_isBounded hSigmab u _
  have hFb j : Bornology.IsBounded (F j) :=
    superlevel_inter_isBounded hGb u _
  have hdown j := mul_le_of_le_one_right (pow_nonneg hdelt.le j) hdelt1.le
  have hEF j : E j ⊆ F j ∩ Sigma := by
    intro P hP
    exact ⟨⟨(hdown j).trans hP.1, hSigmaG hP.2⟩, hP.2⟩
  have hFQ j : F j ∩ Sigma = E (j + 1) := by
    ext P
    constructor
    · intro hP; exact ⟨hP.1.1, hP.2⟩
    · intro hP; exact ⟨⟨hP.1, hSigmaG hP.2⟩, hP.2⟩
  have hlocalLevel j Q r
      (hsub : backwardCylinder Q r ⊆ Sigma) :
      E j ∩ backwardCylinder Q r = {Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r := by
    ext Z
    constructor
    · intro hZ; exact ⟨hZ.1.1, hZ.2⟩
    · intro hZ; exact ⟨⟨hZ.1, hsub hZ.2⟩, hZ.2⟩
  have hmacDensity j Q r (hr : 0 < r)
      (hsub : backwardCylinder Q r ⊆ Sigma) (hbig : r0 * scale ≤ r)
      (hden : (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
        (volume ({Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r)).toReal) :
      ∀ Z ∈ backwardCylinder P0 scale, (3 / 4 : ℝ) * cmac * delta ^ j ≤ u Z := by
    have hb := hmacro p C_A hp A hA P0 scale hscale O hO hGO u hnonneg hu
      Q r ((3 / 4 : ℝ) * delta ^ j) hr hbig hsub (by positivity)
        (hnear A hA Q r (delta ^ j) hr (pow_nonneg hdelt.le j)
          O hO ((closure_mono hsub).trans hSigmaO) u hnonneg hu hden)
    intro Z hZ
    convert hb Z hZ using 1
    ring
  have hSigmaVol : (volume Sigma).toReal = scale ^ (4 * d + 2) * V := by
    dsimp [Sigma]
    rw [← kineticAffine_image_unitCylinder S hscale, volume_affine_image_toReal S hscale]
  have hSigmaVolPos : 0 < (volume Sigma).toReal := by rw [hSigmaVol]; positivity
  have hphysicalSigma : kineticAffine P0 R ''
      backwardCylinder
        (kineticAffine ⟨0, 0, 0⟩ eps (samplingCenter d m)) eps = Sigma := by
    rw [← physical_sampling_image _ heps m]
    rw [image_image]
    have hc0 : kineticAffine P0 R ∘ kineticAffine ⟨0, 0, 0⟩ eps =
        kineticAffine P0 scale := by
      rw [kineticAffine_comp]
      congr 1
      ext i <;> simp [kineticAffine]
    rw [← Function.comp_def, hc0, physical_sampling_image P0 hscale m]
  rw [hphysicalSigma] at hdensity
  have htarget : backwardCylinder P0 (eps * R) = backwardCylinder P0 scale := by rw [mul_comm eps R]
  rw [htarget]
  by_cases hmac : ∃ j : ℕ, j < N ∧ ∃ (Q : KineticPoint d) (r : ℝ),
      0 < r ∧ backwardCylinder Q r ⊆ Sigma ∧ r0 * scale ≤ r ∧
      (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
        (volume ({Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r)).toReal
  · obtain ⟨j, hj, Q, r, hr, hsub, hbig, hden⟩ := hmac
    intro Z hZ
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hdelt.le hdelt1.le hj.le) (by positivity :
      0 ≤ (3 / 4 : ℝ) * cmac)).trans (hmacDensity j Q r hr hsub hbig hden Z hZ)
  let e := fun j : ℕ => (volume (E j)).toReal / (volume Sigma).toReal
  let L0 := C * m * r0 ^ 2 / V
  have hzero : beta ≤ e 0 := by
    apply (le_div_iff₀ hSigmaVolPos).mpr
    simpa [E] using hdensity
  have hstep (j : ℕ) (hj : j < N) : e j ≤ a * (e (j + 1) + L0) := by
    have hcriterion (Q : KineticPoint d) (r : ℝ) (hr : 0 < r)
        (hsub : backwardCylinder Q r ⊆ Sigma)
        (hden : (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
          (volume (E j ∩ backwardCylinder Q r)).toReal) :
        r < r0 * scale ∧ forwardStack Q r m ⊆ F j := by
      rw [hlocalLevel j Q r hsub] at hden
      refine ⟨(by
        by_contra hs
        exact hmac ⟨j, hj, Q, r, hr, hsub, le_of_not_gt hs, hden⟩), ?_⟩
      have hcomp := physical_sampling_comparison_image_subset P0 Q hscale hr m hsub
      have hcompO := (closure_mono hcomp).trans hGO
      have hvis := hstack A hA Q r (delta ^ j) hr (pow_nonneg hdelt.le j)
        O hO hcompO u hnonneg hu hden
      intro Z hZ
      exact ⟨by simpa [mem_ofPred_eq, pow_succ, mul_comm] using hvis Z hZ,
        hcomp (forwardStack_subset_comparison Q hr m hZ)⟩
    have hb := hink m hm eta r0 heta heta1 hr0 hr01 S scale hscale
      (E j) (F j) (hEb j) (hFb j) (hEMeas j) (hFMeas j) (hEF j) hcriterion
    rw [hFQ j] at hb
    apply (div_le_iff₀ hSigmaVolPos).mpr
    have heq : a * (e (j + 1) + L0) * (volume Sigma).toReal =
        a * ((volume (E (j + 1))).toReal + scale ^ (4 * d + 2) * C * (m : ℝ) * r0 ^ 2) := by
      dsimp [e, L0]
      rw [hSigmaVol]
      field_simp
    rw [heq]
    exact hb
  have hterminal := by
    let a := (↑m + 1) / ↑m * (1 - c * eta)
    have hrec : ∀ j < N, a⁻¹ * e j - L0 ≤ e (j + 1) := by
      intro j hj
      have he := mul_le_mul_of_nonneg_left (hstep j hj) (inv_nonneg.mpr ha.le)
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at he
      linarith only [he]
    have hbound : ∀ n, n ≤ N →
        a⁻¹ ^ n * beta - L0 * (∑ k ∈ Finset.range n, a⁻¹ ^ k) ≤ e n := by
      intro n
      induction n with
      | zero => intro _; simpa using hzero
      | succ n ih =>
        intro hn
        rw [ladder_power_sum_succ, pow_succ]
        nlinarith only [(mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn))
          (inv_nonneg.mpr ha.le)), (hrec n (Nat.lt_of_succ_le hn))]
    exact hbound N le_rfl
  have hterminalDense : 1 - eta < e N := by linarith
  exact hmacDensity N S scale hscale Subset.rfl
    ((mul_le_mul_of_nonneg_right hr01.le hscale.le).trans_eq (one_mul scale))
    ((le_div_iff₀ hSigmaVolPos).mp hterminalDense.le)

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory Holder Holder.Growth
open scoped ENNReal MatrixOrder

/-! # The all-density kinetic growth lemma -/

/-- The kinetic growth lemma, with every intermediate estimate proved internally. -/
theorem kinetic_growth_lemma_aux
    d (hd : 1 ≤ d) (lam Lam p C_A : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ theta, 0 < theta ∧ theta < 1 ∧
      ∃ (P_Sigma : KineticPoint d) (r_Sigma : ℝ), 0 < r_Sigma ∧
        closure (backwardCylinder P_Sigma r_Sigma) ⊆
          backwardCylinder ⟨0, 0, 0⟩ 1 ∧
        ∀ beta, 0 < beta → beta ≤ 1 →
          ∃ kappa_beta, 0 < kappa_beta ∧
            ∀ A,
              Measurable (fullKineticCoefficientAt A) →
              (∀ P, (fullKineticCoefficientAt A P).IsSymm) →
              (∀ᵐ P ∂volume,
                lam • 1 ≤ fullKineticCoefficientAt A P) →
              (∀ᵐ P ∂volume,
                fullKineticCoefficientAt A P ≤ Lam • 1) →
              ∀ P₀ R, 0 < R →
              ∀ O, IsOpen O →
                closure (backwardCylinder P₀ R) ⊆ O →
              ∀ u,
                (∀ P ∈ O, 0 ≤ u P) → IsAdmissibleSupersolution A O p C_A u →
                beta * (volume (kineticAffine P₀ R ''
                  backwardCylinder P_Sigma r_Sigma)).toReal ≤
                    (volume ({P | 1 ≤ u P} ∩ (kineticAffine P₀ R ''
                      backwardCylinder P_Sigma r_Sigma))).toReal →
                ∀ P ∈ backwardCylinder P₀ (theta * R), kappa_beta ≤ u P  := by
  obtain ⟨theta, ht, ht1, S, r, hr, hS, hbeta⟩ :=
    exists_growth_parameters d hd lam Lam p C_A hlam hLam hp
  refine ⟨theta, ht, ht1, S, r, hr, hS, ?_⟩
  intro beta hb hb1
  obtain ⟨kappa, hk, hbound⟩ := hbeta beta hb hb1
  refine ⟨kappa, hk, ?_⟩
  intro A hmeas hsym hlo hhi
  exact hbound A ⟨hmeas, hsym, hlo, hhi⟩

end HypoellipticAleksandrov.KineticAleksandrov
