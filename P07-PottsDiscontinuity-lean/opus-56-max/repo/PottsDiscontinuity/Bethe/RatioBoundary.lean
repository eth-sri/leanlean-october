module

public import PottsDiscontinuity.Bethe.AsymptoticEndpoint
public import PottsDiscontinuity.BetheAnsatz.Defs

/-! # Endpoint factors in the eigenvalue ratio

Fixed-rank roots converge to `-π`. The spectral factor there is `Δ`,
so each missing boundary root contributes `|Δ|` to the denominator.
-/

@[expose] public section

open Set Filter Finset Complex
open scoped Topology BigOperators

namespace PottsDiscontinuity.Bethe

open BetheAnsatz

theorem ratio_z_neg_pi : z (-Real.pi) = -1 := by
  rw [z, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm I, Complex.exp_pi_mul_I]
  norm_num

theorem ratio_M_neg_pi (c : ℝ) : M c (z (-Real.pi)) = (anisotropy c) := by
  rw [ratio_z_neg_pi]
  simp  [M, sub_neg_eq_add, one_add_one_eq_two]
  unfold anisotropy
  push_cast
  ring

theorem ratio_continuousAt_M {x : ℝ} (hx : z x ≠ 1) (c : ℝ) :
    ContinuousAt (fun y => M c (z y)) x := by
  have hz : Continuous z := by
    unfold z
    fun_prop
  exact continuousAt_const.sub (continuousAt_const.div
    (continuousAt_const.sub hz.continuousAt) (by grind))

/-- An eventual mesh estimate suffices for endpoint convergence. -/
theorem ratio_tendsto_root_left_of_eventual_mesh {ι : Type*} {f : Filter ι}
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i) → ℝ)
    (hp : ∀ i, p i ∈ S_n (n i)) (d : ι → ℝ) (hd : Tendsto d f (𝓝 0))
    (hdnonneg : ∀ i, 0 ≤ d i)
    (hmesh : ∀ᶠ i in f, ∀ j : Fin (n i + 1),
      rootPartitionPoint (n i) (p i) (hn i) j.succ -
        rootPartitionPoint (n i) (p i) (hn i) j.castSucc ≤ d i)
    (j : ∀ i, Fin (n i)) (J : ℕ) (hrank : ∀ i, (j i).val ≤ J) :
    Tendsto (fun i => p i (j i)) f (𝓝 (-Real.pi)) := by
  have hb : Tendsto (fun i => (J + 1) * d i) f (𝓝 0) := by
    simpa  using hd.const_mul _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hmesh, hb.eventually (gt_mem_nhds hε)] with i hi hbi
  rw [Real.dist_eq, sub_neg_eq_add,
    abs_of_nonneg (by have := ((hp i).1 (j i)).1; linarith)]
  have he := (root_distance_from_boundary (hp i) (hn i) hi (j i)).1
  have hr : (j i).val + 1 ≤ (J : ℝ) + 1 := by
    simp_all
  nlinarith

/-- Fixed-rank roots under the source density-convergence hypotheses. -/
theorem ratio_tendsto_root_left {ι : Type*} {f : Filter ι} {Δ : ℝ} (hΔ : Δ < -1)
    (r : ℕ) (N n : ι → ℕ) (p : ∀ i, Fin (n i) → ℝ)
    (hp : ∀ i, p i ∈ S_n (n i)) (hn : ∀ i, 0 < n i) (hs : ∀ i, 2 * n i ≤ N i)
    (hcount : ∀ i, N i = 2 * (n i + r))
    (hNlim : Tendsto (fun i => (N i : ℝ)) f atTop)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ
      (fun x => rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) x - rho Δ x) (hb i)) f (𝓝 0))
    (j : ∀ i, Fin (n i)) (J : ℕ) (hrank : ∀ i, (j i).val ≤ J) :
    Tendsto (fun i => p i (j i)) f (𝓝 (-Real.pi)) := by
  obtain ⟨m, hm, hmesh⟩ := eventually_rootPartition_gap_le hΔ r N n p hp hn hs hcount hb hlim
  let d := fun i => 2 * (2 * r + 1) / (m * (N i))
  exact ratio_tendsto_root_left_of_eventual_mesh n hn p hp d (by
      have ht := (tendsto_inv_atTop_zero.comp hNlim).const_mul (2 * (2 * r + 1) / m)
      grind) (fun i => by positivity)
    hmesh j J hrank

/-- Continuity of the spectral modulus at the endpoint. -/
theorem ratio_modulus_tendsto_endpoint {ι : Type*} {f : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x f (𝓝 (-Real.pi))) (c : ℝ) :
    Tendsto (fun i => ‖M c (z (x i))‖) f (𝓝 |anisotropy c|) := by
  have ht := (ratio_continuousAt_M (by grind [ratio_z_neg_pi]) c).norm.tendsto.comp hx
  simp_all [ratio_M_neg_pi, Function.comp_def]

/-- The even source term (2), once the fixed-rank endpoint limits are known. -/
theorem ratio_even_boundary_tendsto {ι : Type*} {f : Filter ι} {c : ℝ}
    (hc : 2 < c) (s : ℕ) (x : ι → Fin s → ℝ)
    (hx : ∀ j, Tendsto (fun i => x i j) f (𝓝 (-Real.pi))) :
    Tendsto (fun i => ((∏ j, ‖M c (z (x i j))‖) ^ 2)⁻¹) f
      (𝓝 ((|anisotropy c| ^ s) ^ 2)⁻¹) := by
  have ht := tendsto_finsetProd univ fun j _ => ratio_modulus_tendsto_endpoint (hx j) c
  simp  at ht
  have hΔ := anisotropy_lt_neg_one hc
  simpa  using (ht.pow 2).inv₀ (by
      grind [pow_ne_zero])

end PottsDiscontinuity.Bethe
