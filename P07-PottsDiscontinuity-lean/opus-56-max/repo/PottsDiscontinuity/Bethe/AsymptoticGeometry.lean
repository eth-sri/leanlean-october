module

public import PottsDiscontinuity.Bethe.AsymptoticNearRoots
public import PottsDiscontinuity.Bethe.AsymptoticSpatial
public import PottsDiscontinuity.Bethe.AsymptoticUniformOffset

/-! # Geometric estimates derived from the source density rate -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PottsDiscontinuity.Bethe

/-- A package of finite estimates used by the compactness and Taylor steps.
It contains no limit equation or convergence conclusion. -/
structure OffsetEstimatesAt (N r : ℕ) (h4 : 4 ∣ N) (hr : r ≤ N / 2)
    (hn : 0 < N / 2 - r) (p : Fin (N / 2) → ℝ) (q : Fin (N / 2 - r) → ℝ)
    (B R DP DQ : ℝ) (K : NNReal) : Prop where
  bound : ∀ j, |offsetDisplacement N r h4 hr p q j| ≤ B
  pair : ∀ j k, |offsetDisplacement N r h4 hr p q j - offsetDisplacement N r h4 hr p q k| ≤
    K * |q j - q k|
  near : ∀ j, |offsetLowerRoot N r hr p j - q j| ≤ R / N ∧
    |offsetUpperRoot N r hr p j - q j| ≤ R / N
  meshP : ∀ j : Fin (N / 2 + 1),
    rootPartitionPoint (N / 2) p (by omega) j.succ -
      rootPartitionPoint (N / 2) p (by omega) j.castSucc ≤ DP / N
  meshQ : ∀ j : Fin (N / 2 - r + 1),
    rootPartitionPoint (N / 2 - r) q hn j.succ -
      rootPartitionPoint (N / 2 - r) q hn j.castSucc ≤ DQ / N

theorem root_mesh_le_of_density_lower {N n r : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ S_n n) (hn : 0 < n) (hs : 2 * n ≤ N)
    (hcount : N = 2 * (n + r)) {m : ℝ} (hm : 0 < m)
    (hlower : ∀ x ∈ Icc (-Real.pi) Real.pi, m / 2 ≤ rootStepDensity N n p hp hn hs x)
    (j : Fin (n + 1)) :
    rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc ≤
      (2 * (2 * r + 1) / m) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega)
  apply (rootPartition_gap_le_of_density_lower hp hn hs hm hlower j).trans
  have he : (2 * (2 * r + 1) / m) / N = 2 * (2 * r + 1) / (m * N) := by ring
  simp_all [div_le_div_iff_of_pos_right, rootGapMultiplicity_le_offset]

theorem root_interior_gap_of_mesh {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n) {d : ℝ}
    (hmesh : ∀ j : Fin (n + 1),
      rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc ≤ d)
    (j : ℕ) (hj : j + 1 < n) : p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ d := by
  have hi := hmesh ⟨j + 1, by omega⟩
  grind [rootPartitionPoint]

theorem eventually_offset_estimates_of_density_rate {ι : Type*} {l : Filter ι} {Δ : ℝ}
    (hΔ : Δ < -1) (r : ℕ) (N : ι → ℕ) (h4 : ∀ i, 4 ∣ N i)
    (hr : ∀ i, r ≤ N i / 2) (hN : ∀ i, 0 < N i) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hp : ∀ i, p i ∈ S_n (N i / 2)) (hq : ∀ i, q i ∈ S_n (N i / 2 - r))
    (hNlim : Tendsto (fun i => (N i : ℝ)) l atTop) {E : ℝ} (hE : 0 ≤ E)
    (herror : ∀ᶠ i in l, ∀ x ∈ Icc (-Real.pi) Real.pi,
      |rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x -
        rho Δ x| ≤ E / N i ∧
      |rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i) x -
        rho Δ x| ≤ E / N i) :
    ∃ B R DP DQ : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ 0 ≤ DP ∧ 0 ≤ DQ ∧ ∃ K : NNReal,
      ∀ᶠ i in l, OffsetEstimatesAt (N i) r (h4 i) (hr i) (hn i) (p i) (q i) B R DP DQ K := by
  obtain ⟨m, hm, hmρ⟩ := rho_uniform_lower_bound hΔ
  obtain ⟨C, hC, halign⟩ := offset_alignment_of_density_error hΔ hm hE (hmρ Δ le_rfl)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_rho hΔ).continuousOn
  let M := max M₀ 1 + 1
  let B := 2 * C.exp
  let H := C * (B + 1)
  let DP := 2 / m
  let DQ := 2 * (2 * r + 1) / m
  have hB : 0 ≤ B := by positivity
  have hH : 0 ≤ H := by positivity
  have hDP : 0 ≤ DP := by positivity
  let K : NNReal := ⟨H * M, mul_nonneg hH (by positivity)⟩
  refine ⟨B, B + DP, DP, DQ, hB, add_nonneg hB hDP, hDP, by positivity, K, ?_⟩
  have hElim : Tendsto (fun i => E / (N i : ℝ)) l (𝓝 0) := by
    simpa  [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hNlim).const_mul E
  filter_upwards [herror, hNlim.eventually (eventually_ge_atTop C),
    hElim.eventually (gt_mem_nhds (show (0 : ℝ) < m / 2 by positivity)),
    hElim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with i hi hlarge hsmall hsmall1
  have heq := fun x hx => (hi x hx).2
  have hb := halign (N i) r (h4 i) (hr i) (hN i) (hn i) (p i) (q i) (hp i) (hq i)
    hlarge hsmall.le (fun x hx => (hi x hx).1) heq
  have hlowq : ∀ x ∈ Icc (-Real.pi) Real.pi,
      m / 2 ≤ rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (by omega) x := by
    grind
  have hcountp : N i = 2 * (N i / 2 + 0) := by grind
  have hcountq : N i = 2 * (N i / 2 - r + r) := by
    grind
  have hmeshp : ∀ j : Fin (N i / 2 + 1),
      rootPartitionPoint (N i / 2) (p i) (by grind) j.succ -
        rootPartitionPoint (N i / 2) (p i) (by grind) j.castSucc ≤ DP / N i := by
    intro j
    simpa  using
      root_mesh_le_of_density_lower (hp i) (by grind) (two_mul_half_le N i) hcountp hm (by
        grind) j
  have hupper : ∀ x ∈ Icc (-Real.pi) Real.pi,
      rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (by omega) x ≤ M := by
    intro x hx
    have he := (abs_le.mp (heq x hx)).2
    have hρ  := (le_abs_self _).trans (by simpa using hM₀ x hx)
    grind
  refine ⟨hb.1, ?_, ?_, hmeshp, root_mesh_le_of_density_lower (hq i) (hn i) (two_mul_half_sub_le N r i) hcountq hm hlowq⟩
  · exact offset_root_lipschitz (h4 i) (hr i) (hN i) (hn i) (hq i) hH hupper hb.2
  · exact offset_shifted_roots_near (h4 i) (hr i) (hN i) (hp i) hDP hb.1
      (root_interior_gap_of_mesh (p i) (by grind) hmeshp)

end PottsDiscontinuity.Bethe
