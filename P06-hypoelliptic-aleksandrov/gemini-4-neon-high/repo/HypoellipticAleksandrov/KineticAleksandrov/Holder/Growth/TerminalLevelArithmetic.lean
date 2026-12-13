module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.MacroscopicPropagationCorridor
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.ReferenceGeometryAffine
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.ReferenceGeometryBasic
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
open PDE Real

section
open Set
/-- The literal cap-center point has strict margins in the source cap. -/
theorem reference_cap_center_mem (d : ℕ) :
    (⟨-(3 / 16 : ℝ), 0, 0⟩ : KineticPoint d) ∈ cap d := by
  norm_num [cap, euclideanBall, vecEuclideanNorm, vecNormSq, vecDot]

section
variable {d : ℕ}

/-- The cap-center affine image is exactly the source propagation start. -/
theorem cap_center_affine (P : KineticPoint d) (r : ℝ) :
    kineticAffine P r (⟨-(3 / 16 : ℝ), 0, 0⟩ : KineticPoint d) =
      ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ := by
  ext i
  all_goals simp only [kineticAffine, stackStartTime, stackStartPosition,
    smul_zero, add_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals ring

/-- Every sampling subcylinder's cap center is a valid reference-path start. -/
theorem sampling_cap_center_mem (m : ℕ) (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ samplingCylinder d m) :
    (⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ : KineticPoint d) ∈
      closure (samplingCylinder d m) := by
  apply subset_closure
  apply hsub
  rw [← cap_center_affine P r]
  apply (kineticAffine_mem_cylinder P _ hr).mpr
  exact (closedCap_subset_unitCylinder d) (cap_subset_closedCap d (reference_cap_center_mem d))

/-- The physical image of an initial tangent is the tangent at the physical initial point. -/
theorem physicalPath_initial_tangent (P0 S : KineticPoint d) {scale : ℝ}
    (hscale : 0 < scale) (x v : ℝ → Vec d)
    (hleft : ∀ s ≤ 0, x s = S.position + s • S.velocity ∧ v s = S.velocity)
    (s : ℝ) (hs : s ≤ 0) :
    physicalPathPosition P0 scale S.time x s =
        (kineticAffine P0 scale S).position + s • (kineticAffine P0 scale S).velocity ∧
      physicalPathVelocity P0 scale v s = (kineticAffine P0 scale S).velocity := by
  have he := hleft (s / scale ^ 2) (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg scale))
  constructor
  · unfold physicalPathPosition
    rw [he.1]
    ext i
    simp
    field_simp
    ring
  · unfold physicalPathVelocity
    rw [he.2]
    rfl

/-- Transported path endpoints match the affine target exactly. -/
theorem physicalPath_endpoint (P0 S P : KineticPoint d) {scale : ℝ}
    (hscale : scale ≠ 0) (x v : ℝ → Vec d)
    (hx : x (P.time - S.time) = P.position) (hv : v (P.time - S.time) = P.velocity) :
    physicalPathPosition P0 scale S.time x (scale ^ 2 * (P.time - S.time)) =
        (kineticAffine P0 scale P).position ∧
      physicalPathVelocity P0 scale v (scale ^ 2 * (P.time - S.time)) =
        (kineticAffine P0 scale P).velocity := by
  have ht : (scale ^ 2 * (P.time - S.time)) / scale ^ 2 = P.time - S.time := by
    field_simp
  constructor
  · unfold physicalPathPosition
    rw [ht, hx]
    ext i
    simp only [kineticAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · unfold physicalPathVelocity
    rw [ht, hv]
    rfl

/-- Affine composition identifies the physical source cap center without coordinate changes. -/
theorem physical_cap_center (P0 P : KineticPoint d) (scale r : ℝ) :
    kineticAffine P0 scale
        (⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ : KineticPoint d) =
      ⟨stackStartTime (kineticAffine P0 scale P) (scale * r),
        stackStartPosition (kineticAffine P0 scale P) (scale * r),
        (kineticAffine P0 scale P).velocity⟩ := by
  rw [← cap_center_affine P r]
  have hc := congrFun (kineticAffine_comp P0 P scale r)
    (⟨-(3 / 16 : ℝ), 0, 0⟩ : KineticPoint d)
  exact hc.trans (cap_center_affine _ _)

/-- The fixed macroscopic initial tube is contained in the cap of any larger sampling radius. -/
theorem macroscopic_initial_subset_cap (P0 P : KineticPoint d)
    {scale r0 r : ℝ} (hscale : 0 < scale) (hr0 : 0 < r0) (hr : r0 ≤ r)
    (x v : ℝ → Vec d)
    (hleft : ∀ s ≤ 0,
      x s = stackStartPosition P r + s • P.velocity ∧ v s = P.velocity) :
    corridor (kineticAffine P0 scale
        (⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ : KineticPoint d)).time
      (-((r0 ^ 2 / 32) * scale ^ 2)) 0 ((r0 ^ 3 / 1024) * scale ^ 3)
      ((r0 / 16) * scale)
      (physicalPathPosition P0 scale (stackStartTime P r) x)
      (physicalPathVelocity P0 scale v) ⊆
      kineticAffine (kineticAffine P0 scale P) (scale * r) '' cap d := by
  let S : KineticPoint d := ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩
  have hc := physical_cap_center P0 P scale r
  have ht := congrArg KineticPoint.time hc
  have hx := congrArg KineticPoint.position hc
  have hv := congrArg KineticPoint.velocity hc
  have hrp := hr0.trans_le hr
  have hsq := pow_le_pow_left₀ hr0.le hr 2
  have hcube := pow_le_pow_left₀ hr0.le hr 3
  have hleft' (s : ℝ) (hs : s ≤ 0) :=
    physicalPath_initial_tangent P0 S hscale x v hleft s hs
  have hinc := initial_corridor_subset_cap (kineticAffine P0 scale P)
    (mul_pos hscale hrp)
    (physicalPathPosition P0 scale S.time x) (physicalPathVelocity P0 scale v)
    (fun s hs => by simpa only [S, hx, hv] using hleft' s hs)
  rw [ht]
  apply Subset.trans _ hinc
  apply corridor_mono
  · rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg scale)]
  · exact le_rfl
  · rw [mul_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hcube (pow_nonneg hscale.le 3)]
  · nlinarith [mul_le_mul_of_nonneg_left hr hscale.le]

/-- The physical sampling cylinder is the affine image of its literal reference cylinder. -/
theorem physical_sampling_image (P0 : KineticPoint d) {scale : ℝ}
    (hscale : 0 < scale) (m : ℕ) :
    kineticAffine P0 scale '' samplingCylinder d m =
      backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale := by
  rw [samplingCylinder, kineticAffine_image_cylinder P0 _ scale 1 hscale zero_lt_one,
    mul_one]

/-- Every physical sampling subcylinder has an exact positive-radius reference preimage. -/
theorem physical_sampling_subcylinder (P0 P : KineticPoint d)
    {scale r : ℝ} (hscale : 0 < scale) (hr : 0 < r) (m : ℕ)
    (hsub : backwardCylinder P r ⊆
      backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale) :
    backwardCylinder (kineticAffineInverse P0 scale P) (r / scale) ⊆
      samplingCylinder d m := by
  have hi := kineticAffine_image_cylinder P0 (kineticAffineInverse P0 scale P)
    scale (r / scale) hscale (div_pos hr hscale)
  rw [kineticAffine_apply_inverse P0 hscale.ne', mul_div_cancel₀ r hscale.ne'] at hi
  intro Z hZ
  have hp := hsub (hi ▸ (mem_image_of_mem (kineticAffine P0 scale) hZ))
  rw [← physical_sampling_image P0 hscale m] at hp
  have hp' := (mem_kineticAffine_image_iff P0 _ hscale.ne' _).mp hp
  simpa only [kineticAffineInverse_apply P0 hscale.ne'] using hp'

/-- The local stack-comparison closure lies in the same physical reference closure. -/
theorem physical_sampling_comparison_image_subset (P0 P : KineticPoint d)
    {scale r : ℝ} (hscale : 0 < scale) (hr : 0 < r) (m : ℕ)
    (hsub : backwardCylinder P r ⊆
      backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale) :
    kineticAffine P r '' stackComparisonRegion d m ⊆
      kineticAffine P0 scale '' referenceRegion d m (referenceBound m) := by
  let Q := kineticAffineInverse P0 scale P
  have hQ := physical_sampling_subcylinder P0 P hscale hr m hsub
  have hi := sampling_comparison_image_subset m Q (div_pos hr hscale) hQ
  have hc : kineticAffine P r = kineticAffine P0 scale ∘ kineticAffine Q (r / scale) := by
    rw [kineticAffine_comp, kineticAffine_apply_inverse P0 hscale.ne',
      mul_div_cancel₀ r hscale.ne']
  rw [hc]
  rintro Z ⟨Y, hY, rfl⟩
  exact ⟨kineticAffine Q (r / scale) Y, hi ⟨Y, hY, rfl⟩, rfl⟩

/-- The comparison region contains each entire forward stack, including its top face. -/
theorem forwardStack_subset_comparison (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (m : ℕ) :
    forwardStack P r m ⊆ kineticAffine P r '' stackComparisonRegion d m := by
  rw [← kineticAffine_image_forwardStack P hr m]
  apply image_mono
  exact subset_closure.trans (stackComparisonRegion_geometry d m).2.2.2

/-- Sampling-cylinder closures remain inside the buffered comparison closure. -/
theorem physical_sampling_closure_subset (P0 : KineticPoint d) {scale : ℝ}
    (hscale : 0 < scale) (m : ℕ) :
    closure (backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale) ⊆
      closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) := by
  rw [← physical_sampling_image P0 hscale m]
  apply closure_mono
  apply image_mono
  exact subset_closure.trans (sampling_closure_subset_reference d m (referenceBound_large m))
end

end

section
open scoped BigOperators
/-- The power sum has the shifted recurrence used in the density ladder. -/
theorem ladder_power_sum_succ (q : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), q ^ k) =
      q * (∑ k ∈ Finset.range n, q ^ k) + 1 := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ, pow_zero]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The exact source ladder gives its terminal-level lower bound by numeric induction. -/
theorem density_ladder_numeric {a beta L0 : ℝ} (ha : 0 < a) (e : ℕ → ℝ) (N : ℕ)
    (hzero : beta ≤ e 0) (hstep : ∀ j < N, e j ≤ a * (e (j + 1) + L0)) :
    a⁻¹ ^ N * beta - L0 * (∑ k ∈ Finset.range N, a⁻¹ ^ k) ≤ e N := by
  have hrec : ∀ j < N, a⁻¹ * e j - L0 ≤ e (j + 1) := by
    intro j hj
    have he := mul_le_mul_of_nonneg_left (hstep j hj) (inv_nonneg.mpr ha.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at he
    linarith only [he]
  have hbound : ∀ n, n ≤ N →
      a⁻¹ ^ n * beta - L0 * (∑ k ∈ Finset.range n, a⁻¹ ^ k) ≤ e n := by
    intro n
    induction n with
    | zero => intro _; simpa only [pow_zero, one_mul, Finset.range_zero,
        Finset.sum_empty, mul_zero, sub_zero] using hzero
    | succ n ih =>
      intro hn
      have he := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn))
        (inv_nonneg.mpr ha.le)
      have hr := hrec n (Nat.lt_of_succ_le hn)
      rw [ladder_power_sum_succ, pow_succ]
      nlinarith
  exact hbound N le_rfl

/-- Fixing N first allows the source leakage radius to be chosen strictly positive and small. -/
theorem exists_density_leakage_choice {a eta beta C V : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (_heta1 : eta < 1) (hbeta : 0 < beta) (hC : 0 < C) (hV : 0 < V)
    (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, 1 ≤ N ∧ a⁻¹ ^ N * beta > 1 - eta ∧
      ∃ r0 : ℝ, 0 < r0 ∧ r0 < 1 ∧
        (C * (m : ℝ) * r0 ^ 2 / V) * (∑ k ∈ Finset.range N, a⁻¹ ^ k) <
          a⁻¹ ^ N * beta - (1 - eta) := by
  have hq := (one_lt_inv₀ ha).mpr ha1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 - eta) / beta) hq
  let N := n + 1
  have hN : 1 ≤ N := by dsimp only [N]; omega
  have hn' := pow_le_pow_right₀ hq.le (Nat.le_succ n)
  have hbig :=
    (div_lt_iff₀ hbeta).mp (hn.trans_le hn')
  let S := ∑ k ∈ Finset.range N, a⁻¹ ^ k
  have hS : 0 < S := Finset.sum_pos (fun k _ => pow_pos (inv_pos.mpr ha) k)
    (Finset.nonempty_range_iff.mpr (by omega))
  let D := (C * (m : ℝ) / V) * S
  have hD : 0 < D := mul_pos (div_pos (mul_pos hC (Nat.cast_pos.mpr hm)) hV) hS
  let gap := a⁻¹ ^ N * beta - (1 - eta)
  have hgap : 0 < gap := sub_pos.mpr hbig
  let r0 := min (1 / 2 : ℝ) (sqrt (gap / (2 * D)))
  have hr0 : 0 < r0 := lt_min (by norm_num) (sqrt_pos.mpr (by positivity))
  have hr01 : r0 < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrsq : r0 ^ 2 ≤ gap / (2 * D) := by
    have he := (sq_le_sq₀ hr0.le (sqrt_nonneg _)).mpr (min_le_right _ _)
    rwa [sq_sqrt (by positivity : 0 ≤ gap / (2 * D))] at he
  have hhalf : D * r0 ^ 2 ≤ gap / 2 := by
    have he := mul_le_mul_of_nonneg_left hrsq hD.le
    apply he.trans_eq
    field_simp
  refine ⟨N, hN, hbig, r0, hr0, hr01, ?_⟩
  have heq : (C * (m : ℝ) * r0 ^ 2 / V) * S = D * r0 ^ 2 := by
    ring
  rw [heq]
  exact hhalf.trans_lt (by dsimp only [gap] at hgap ⊢; linarith only [hgap])
end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
