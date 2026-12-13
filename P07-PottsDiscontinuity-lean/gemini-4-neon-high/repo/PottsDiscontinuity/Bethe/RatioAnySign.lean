module

public import PottsDiscontinuity.Analysis.Section4SourceIntegral
public import PottsDiscontinuity.Bethe.Asymptotic29
public import PottsDiscontinuity.Bethe.RatioProfile

@[expose] public section

open Set Filter MeasureTheory Finset Complex
open scoped Topology BigOperators

namespace PottsDiscontinuity.Bethe

open BetheAnsatz

-- Section 1: Density limits and central root gaps

private lemma ratio_densityNorm_tendsto_of_rate {ι : Type*} {l : Filter ι} {Δ K : ℝ}
    (hΔ : Δ < -1) (N : ι → ℕ) (hN : Tendsto (fun i => (N i : ℝ)) l atTop) (f : ι → ℝ → ℝ)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * f i (kMap (lamOf Δ) α)|))
    (hrate : ∀ᶠ i in l, densityNorm Δ hΔ (f i) (hb i) ≤ K / N i) :
    Tendsto (fun i => densityNorm Δ hΔ (f i) (hb i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hrate, (tendsto_const_nhds.div_atTop hN).eventually (gt_mem_nhds hε)] with i hi hKi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityNorm_nonneg hΔ _ (hb i))]; exact hi.trans_lt hKi

private lemma ratio_density_moving_tendsto {ι : Type*} {l : Filter ι} {Δ x₀ : ℝ}
    (hΔ : Δ < -1) (f : ι → ℝ → ℝ)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * (f i (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => f i x - rho Δ x) (hb i)) l (𝓝 0))
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc (-Real.pi) Real.pi) (hxlim : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (rho Δ x₀)) := by
  have he := tendsto_densityNorm_div hΔ (fun i y => f i y - rho Δ y) hb hlim
  have hρ := (continuous_rho hΔ).continuousAt.tendsto.comp hxlim
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε)), Metric.tendsto_nhds.1 hρ (ε / 2) (half_pos hε)] with i hi hρi
  have herr := abs_le_densityNorm_div hΔ (fun y => f i y - rho Δ y) (hb i) (hx i)
  rw [Real.dist_eq] at hρi ⊢; dsimp only [Function.comp_def] at hρi
  have htri := abs_add_le (f i (x i) - rho Δ (x i)) (rho Δ (x i) - rho Δ x₀); rw [sub_add_sub_cancel] at htri; linarith

private lemma ratio_density_eventually_bounded {ι : Type*} {l : Filter ι} {Δ : ℝ} (hΔ : Δ < -1)
    (f : ι → ℝ → ℝ)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * (f i (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => f i x - rho Δ x) (hb i)) l (𝓝 0)) :
    ∃ M ≥ 0, ∀ᶠ i in l, ∀ x ∈ Icc (-Real.pi) Real.pi, f i x ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_rho hΔ).continuousOn
  refine ⟨max M₀ 1 + 1, by linarith [le_max_right M₀ 1], ?_⟩
  filter_upwards [(tendsto_densityNorm_div hΔ (fun i x => f i x - rho Δ x) hb hlim).eventually (gt_mem_nhds one_pos)] with i hi x hx
  have herror := (abs_le.1 (abs_le_densityNorm_div hΔ (fun x => f i x - rho Δ x) (hb i) hx)).2
  have hρ : rho Δ x ≤ M₀ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM₀ x hx)
  linarith [le_max_left M₀ 1]

private lemma ratio_gap_tendsto_at_zero {ι : Type*} {l : Filter ι} {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ι → ℕ) (q : ∀ i, Fin (n i) → ℝ) (hq : ∀ i, q i ∈ S_n (n i))
    (hn : ∀ i, 0 < n i) (hs : ∀ i, 2 * n i ≤ N i)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (n i) (q i) (hq i) (hn i) (hs i) (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (n i) (q i) (hq i) (hn i) (hs i) x - rho Δ x) (hb i)) l (𝓝 0))
    (j : ∀ i, Fin (n i)) (hj : ∀ i, (j i).val + 1 < n i) (hzero : Tendsto (fun i => q i (j i)) l (𝓝 0)) :
    Tendsto (fun i => (N i : ℝ) * (q i ⟨(j i).val + 1, hj i⟩ - q i (j i))) l (𝓝 (rho Δ 0)⁻¹) := by
  have ht := (ratio_density_moving_tendsto hΔ (fun i => rootStepDensity (N i) (n i) (q i) (hq i) (hn i) (hs i)) hb hlim
    (fun i => q i (j i)) (fun i => Ioo_subset_Icc_self ((hq i).1 _)) hzero).inv₀ (rho_pos hΔ 0).ne'
  refine ht.congr fun i => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hn i).ne'
  have hcast := rootStepDensity_cast hk.symm (q i) (hq i) (by omega) (hn i) (by have := hs i; omega) (hs i)
  let q' : Fin (k + 1) → ℝ := fun t => q i (Fin.cast hk.symm t)
  let t : Fin k := ⟨(j i).val, by have := hj i; omega⟩
  have he₀ : Fin.cast hk.symm t.castSucc = j i := Fin.ext rfl
  have he₁ : Fin.cast hk.symm t.succ = ⟨(j i).val + 1, hj i⟩ := Fin.ext rfl
  have hcell : q' t.castSucc ≤ q i (j i) ∧ q i (j i) < q' t.succ := by
    dsimp only [q']; rw [he₀, he₁]; exact ⟨le_rfl, (hq i).2.1 (by change (j i).val < (j i).val + 1; omega)⟩
  rw [← congrFun hcast (q i (j i)), rootStepDensity_interior (mem_S_n_cast hk.symm (hq i)) (by have := hs i; omega) t hcell]
  rw [he₀, he₁, one_div, inv_inv]

-- Section 2: Endpoint factors

private lemma ratio_tendsto_root_left_of_eventual_mesh {ι : Type*} {f : Filter ι}
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i) → ℝ) (hp : ∀ i, p i ∈ S_n (n i))
    (d : ι → ℝ) (hd : Tendsto d f (𝓝 0)) (hd0 : ∀ i, 0 ≤ d i)
    (hmesh : ∀ᶠ i in f, ∀ j : Fin (n i + 1), rootPartitionPoint (n i) (p i) (hn i) j.succ - rootPartitionPoint (n i) (p i) (hn i) j.castSucc ≤ d i)
    (j : ∀ i, Fin (n i)) (J : ℕ) (hrank : ∀ i, (j i).val ≤ J) :
    Tendsto (fun i => p i (j i)) f (𝓝 (-Real.pi)) := by
  have hb : Tendsto (fun i => ((J : ℝ) + 1) * d i) f (𝓝 0) := by simpa only [mul_zero] using hd.const_mul ((J : ℝ) + 1)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hmesh, hb.eventually (gt_mem_nhds hε)] with i hi hbi
  rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith [((hp i).1 (j i)).1])]
  have hr : ((j i).val : ℝ) + 1 ≤ (J : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hrank i) 1
  exact (root_distance_from_boundary (hp i) (hn i) hi (j i)).1.trans_lt ((mul_le_mul_of_nonneg_right hr (hd0 i)).trans_lt hbi)

private lemma ratio_tendsto_root_left {ι : Type*} {f : Filter ι} {Δ : ℝ} (hΔ : Δ < -1)
    (N : ι → ℕ) (h4 : ∀ i, 4 ∣ N i) (hN : ∀ i, 0 < N i) (p : ∀ i, Fin (N i / 2) → ℝ) (hp : ∀ i, p i ∈ S_n (N i / 2))
    (hNlim : Tendsto (fun i => (N i : ℝ)) f atTop)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2) (p i) (hp i) (by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega) (by omega)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2) (p i) (hp i)
      (by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega) (by omega) x - rho Δ x) (hb i)) f (𝓝 0))
    (j : ∀ i, Fin (N i / 2)) (J : ℕ) (hrank : ∀ i, (j i).val ≤ J) :
    Tendsto (fun i => p i (j i)) f (𝓝 (-Real.pi)) := by
  have hnP (i : ι) : 0 < N i / 2 := by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega
  have hcount (i : ι) : N i = 2 * (N i / 2 + 0) := by obtain ⟨z, hz⟩ := h4 i; omega
  obtain ⟨m, hm, hmesh⟩ := eventually_rootPartition_gap_le hΔ 0 N (fun i => N i / 2) p hp hnP (fun i => by omega) hcount hb hlim
  have hd : Tendsto (fun i => 2 * (2 * (0 : ℕ) + 1 : ℝ) / (m * (N i : ℝ))) f (𝓝 0) := by
    simpa only [div_mul_eq_div_mul_one_div, one_div, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hNlim).const_mul (2 * (2 * (0 : ℕ) + 1 : ℝ) / m)
  exact ratio_tendsto_root_left_of_eventual_mesh _ hnP p hp _ hd (fun i => by positivity) hmesh j J hrank

private lemma ratio_modulus_tendsto_endpoint {ι : Type*} {f : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x f (𝓝 (-Real.pi))) (c : ℝ) :
    Tendsto (fun i => ‖M c (z (x i))‖) f (𝓝 |anisotropy c|) := by
  have hzpi : z (-Real.pi) = -1 := by
    rw [z, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm I, Complex.exp_pi_mul_I]; norm_num
  have hMpi : M c (z (-Real.pi)) = (anisotropy c : ℂ) := by
    rw [hzpi]; simp only [M, sub_neg_eq_add, one_add_one_eq_two]; unfold anisotropy; push_cast; ring
  have hcM : ContinuousAt (fun y => M c (z y)) (-Real.pi) := by
    have hz : Continuous (z : ℝ → ℂ) := by unfold z; fun_prop
    unfold M; exact continuousAt_const.sub (continuousAt_const.div (continuousAt_const.sub hz.continuousAt) (by rw [hzpi]; norm_num))
  simpa only [hMpi, Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using hcM.norm.tendsto.comp hx

-- Section 3: Canonical root projection and interior quadrature

private noncomputable def ratioRootIndex {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (x : ℝ) : Fin n :=
  if h : (univ.filter (fun j => q j ≤ x)).Nonempty then (univ.filter (fun j => q j ≤ x)).max' h else ⟨0, hn⟩

private lemma ratio_rootIndex_on_cell {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : StrictMono q)
    (j : Fin n) (hj : j.val + 1 < n) {x : ℝ} (hx : q j ≤ x ∧ x < q ⟨j.val + 1, hj⟩) :
    ratioRootIndex hn q x = j := by
  classical
  let s := univ.filter (fun j => q j ≤ x)
  have hjmem : j ∈ s := mem_filter.2 ⟨mem_univ _, hx.1⟩
  have hs : s.Nonempty := ⟨j, hjmem⟩
  change (if h : s.Nonempty then s.max' h else ⟨0, hn⟩) = j; rw [dite_eq_left hs]
  refine le_antisymm (Finset.max'_le _ _ _ fun i hi => ?_) (Finset.le_max' s j hjmem)
  by_contra h
  have hle : (⟨j.val + 1, hj⟩ : Fin n) ≤ i := by change j.val + 1 ≤ i.val; have : j.val < i.val := lt_of_not_ge h; omega
  linarith [hq.monotone hle, (mem_filter.1 hi).2, hx.2]

private lemma ratio_rootIndex_cell {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : StrictMono q) {x : ℝ}
    (hleft : q ⟨0, hn⟩ ≤ x) (hright : x < q ⟨n - 1, by omega⟩) :
    ∃ hj : (ratioRootIndex hn q x).val + 1 < n, q (ratioRootIndex hn q x) ≤ x ∧ x < q ⟨(ratioRootIndex hn q x).val + 1, hj⟩ := by
  obtain ⟨j, hj, hcell⟩ := exists_interior_root_cell hn q hleft hright
  rw [ratio_rootIndex_on_cell hn q hq j hj hcell]; exact ⟨hj, hcell⟩

private lemma ratio_offsetFunction_eq_predecessor {N r : ℕ} (h4 : 4 ∣ N) (hr : r ≤ N / 2)
    (hn : 0 < N / 2 - r) (p : Fin (N / 2) → ℝ) (q : Fin (N / 2 - r) → ℝ) (hq : q ∈ S_n (N / 2 - r)) (x : ℝ) :
    offsetFunction N r h4 hr p q hn x = offsetDisplacement N r h4 hr p q (ratioRootIndex hn q x) := by
  classical
  by_cases hleft : x < q ⟨0, hn⟩
  · have hs : (univ.filter (fun j => q j ≤ x)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun j hj => by linarith [(mem_filter.1 hj).2, hq.2.1.monotone (show (⟨0, hn⟩ : Fin (N / 2 - r)) ≤ j from Nat.zero_le _)]
    simp only [offsetFunction, ratioRootIndex, hs, Finset.not_nonempty_empty, ↓reduceDIte, ite_eq_left hleft]
  by_cases hright : q ⟨N / 2 - r - 1, by omega⟩ ≤ x
  · let s := univ.filter (fun j => q j ≤ x)
    let j : Fin (N / 2 - r) := ⟨N / 2 - r - 1, by omega⟩
    have hj : j ∈ s := mem_filter.2 ⟨mem_univ _, hright⟩
    have hs : s.Nonempty := ⟨j, hj⟩
    have hidx : ratioRootIndex hn q x = j := by
      change (if h : s.Nonempty then s.max' h else ⟨0, hn⟩) = j; rw [dite_eq_left hs]
      exact le_antisymm (by change (s.max' hs).val ≤ N / 2 - r - 1; have := (s.max' hs).isLt; omega) (Finset.le_max' s j hj)
    rw [hidx]; simp only [offsetFunction, j, ite_eq_right hleft, ite_eq_left hright]
  obtain ⟨hj, hcell⟩ := ratio_rootIndex_cell hn q hq.2.1 (le_of_not_gt hleft) (lt_of_not_ge hright)
  exact offsetFunction_on_cell h4 hr hn hq.2.1 (ratioRootIndex hn q x) hj hcell

private noncomputable def ratioInteriorTest {k : ℕ} (N : ℕ) (p : Fin (k + 1) → ℝ) (v : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin k, (Ico (p j.castSucc) (p j.succ)).indicator (fun _ => v j.castSucc / ((N : ℝ) * (p j.succ - p j.castSucc))) x

private lemma ratio_interiorTest_outside {k N : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ)
    {x : ℝ} (hx : x < p 0 ∨ p (Fin.last k) ≤ x) : ratioInteriorTest N p v x = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hcell => by
    rcases hx with h | h
    · linarith [hp.2.1.monotone (show (0 : Fin (k + 1)) ≤ j.castSucc from Fin.zero_le _), hcell.1]
    · linarith [hp.2.1.monotone (show j.succ ≤ Fin.last k from Fin.le_last _), hcell.2]) _

private lemma ratio_interiorTest_eq_density {k N : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ∈ S_n (k + 1))
    (hs : 2 * (k + 1) ≤ N) (v : Fin (k + 1) → ℝ) (j : Fin k) {x : ℝ} (hx : p j.castSucc ≤ x ∧ x < p j.succ) :
    ratioInteriorTest N p v x = v j.castSucc * rootStepDensity N (k + 1) p hp (by omega) hs x := by
  have hon : ratioInteriorTest N p v x = v j.castSucc / ((N : ℝ) * (p j.succ - p j.castSucc)) := by
    unfold ratioInteriorTest; rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem (show x ∈ Ico (p j.castSucc) (p j.succ) from hx) _
    · intro l _ hlj; refine indicator_of_notMem (fun hc => ?_) _
      rcases lt_or_gt_of_ne hlj with h | h
      · linarith [hp.2.1.monotone (show l.succ ≤ j.castSucc by change l.val + 1 ≤ j.val; exact h), hx.1, hc.2]
      · linarith [hp.2.1.monotone (show j.succ ≤ l.castSucc by change j.val + 1 ≤ l.val; exact h), hx.2, hc.1]
    · simp
  rw [hon, rootStepDensity_interior hp hs j hx]; ring

private lemma ratio_logsum_tendsto_of_geometry {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {c C M : ℝ} (hc : 2 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (N k : ι → ℕ) (hN : ∀ i, 0 < N i)
    (q a : ∀ i, Fin (k i + 1) → ℝ) (hq : ∀ i, q i ∈ S_n (k i + 1))
    (ha : ∀ i j, a i j ∈ Ioo (-Real.pi) Real.pi) (hs : ∀ i, 2 * (k i + 1) ≤ N i)
    (hNlim : Tendsto (fun i => (N i : ℝ)) l atTop)
    (d : ι → ℝ) (hd : Tendsto d l (𝓝 0)) (hd0 : ∀ i, 0 ≤ d i)
    (hmesh : ∀ᶠ i in l, ∀ j : Fin (k i + 1 + 1), rootPartitionPoint (k i + 1) (q i) (by omega) j.succ -
      rootPartitionPoint (k i + 1) (q i) (by omega) j.castSucc ≤ d i)
    (hshift : ∀ᶠ i in l, ∀ j, |(N i : ℝ) * (q i j - a i j)| ≤ C * |q i j|)
    (hupper : ∀ᶠ i in l, ∀ x ∈ Icc (-Real.pi) Real.pi, rootStepDensity (N i) (k i + 1) (q i) (hq i) (by omega) (hs i) x ≤ M)
    (w E : ℝ → ℝ)
    (hρ : ∀ x ∈ Ioo (-Real.pi) Real.pi, Tendsto (fun i => rootStepDensity (N i) (k i + 1) (q i) (hq i) (by omega) (hs i) x) l (𝓝 (w x)))
    (he : ∀ x ∈ Ioo (-Real.pi) Real.pi, x ≠ 0 →
      Tendsto (fun i => (N i : ℝ) * (q i (ratioRootIndex (by omega) (q i) x) - a i (ratioRootIndex (by omega) (q i) x))) l (𝓝 (E x))) :
    Tendsto (fun i => ∑ j, (ratioEll c (q i j) - ratioEll c (a i j))) l
      (𝓝 (∫ x in Icc (-Real.pi) Real.pi, ratioEllPrime c x * E x * w x)) := by
  have hc2 : 4 < c ^ 2 := by nlinarith
  let B := Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 + Real.pi ^ 2 / 4
  have hB : 0 ≤ B := add_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (sq_nonneg _)) (by positivity)
  let L := 2 * B * C
  have hL : 0 ≤ L := by positivity
  let F : ι → ℝ → ℝ := fun i => ratioInteriorTest (N i) (q i) (fun j => (N i : ℝ) * (ratioEll c (q i j) - ratioEll c (a i j)))
  let g : ℝ → ℝ := (Icc (-Real.pi) Real.pi).indicator (fun x => ratioEllPrime c x * E x * w x)
  let bound : ℝ → ℝ := (Icc (-Real.pi) Real.pi).indicator (fun _ => L * M)
  have hfirst := ratio_tendsto_root_left_of_eventual_mesh (fun i => k i + 1) (fun _ => by omega) q hq d hd hd0 hmesh (fun _ => 0) 0 (fun _ => le_rfl)
  have hlast : Tendsto (fun i => q i (Fin.last (k i))) l (𝓝 Real.pi) := by
    have heq (i : ι) : q i (Fin.last (k i)) = -q i 0 := by simpa only [Fin.rev_zero] using (hq i).2.2 0
    simpa only [heq, neg_neg] using hfirst.neg
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) := Eventually.of_forall fun i =>
    (integrable_finsetSum _ fun _ _ => (integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))).aestronglyMeasurable
  have hbound : ∀ᶠ i in l, ∀ᵐ x, ‖F i x‖ ≤ bound x := by
    filter_upwards [hshift, hupper, hNlim.eventually (eventually_ge_atTop (2 * C))] with i hi hu hiN
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]; dsimp only [F, bound]
    by_cases hx : x ∈ Icc (-Real.pi) Real.pi
    · rw [indicator_of_mem hx]
      by_cases hlt : x < q i 0
      · rw [ratio_interiorTest_outside (hq i) _ (Or.inl hlt), abs_zero]; positivity
      by_cases hgt : q i (Fin.last (k i)) ≤ x
      · rw [ratio_interiorTest_outside (hq i) _ (Or.inr hgt), abs_zero]; positivity
      obtain ⟨j, hj, hjx⟩ := exists_interior_root_cell (by omega) (q i) (le_of_not_gt hlt) (lt_of_not_ge hgt)
      let idx : Fin (k i) := ⟨j.val, by omega⟩
      have hcell : q i idx.castSucc ≤ x ∧ x < q i idx.succ := hjx
      rw [ratio_interiorTest_eq_density (hq i) (hs i) _ idx hcell, abs_mul]
      have hr0 : 0 ≤ rootStepDensity (N i) (k i + 1) (q i) (hq i) (by omega) (hs i) x := by
        rw [rootStepDensity_interior (hq i) (hs i) idx hcell]
        exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ((hq i).2.1.monotone (Fin.castSucc_le_succ idx))))
      rw [abs_of_nonneg hr0]
      exact mul_le_mul (ratio_scaled_root_log_bound hc (hN i) hC hiN ((hq i).1 _) (ha i _) (hi _)) (hu x hx) hr0 hL
    · rw [indicator_of_notMem hx, ratio_interiorTest_outside (hq i) _ (by
        by_cases hlo : x < -Real.pi
        · exact Or.inl (hlo.trans ((hq i).1 0).1)
        · exact Or.inr (((hq i).1 (Fin.last (k i))).2.le.trans (le_of_lt (lt_of_not_ge fun h => hx ⟨le_of_not_gt hlo, h⟩)))), abs_zero]
  have hpoint : ∀ᵐ x, Tendsto (fun i => F i x) l (𝓝 (g x)) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume Real.pi, Measure.ae_ne volume (-Real.pi)] with x hx0 hxp hxm
    by_cases hx : x ∈ Icc (-Real.pi) Real.pi
    · have hxoo : x ∈ Ioo (-Real.pi) Real.pi := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm), lt_of_le_of_ne hx.2 hxp⟩
      let u : ι → ℝ := fun i => q i (ratioRootIndex (by omega) (q i) x)
      let v : ι → ℝ := fun i => a i (ratioRootIndex (by omega) (q i) x)
      have hu : Tendsto u l (𝓝 x) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [hmesh, hfirst.eventually (gt_mem_nhds hxoo.1), hlast.eventually (lt_mem_nhds hxoo.2), hd.eventually (gt_mem_nhds hε)] with i hi hl' hr' hdi
        obtain ⟨hj, hcell⟩ := ratio_rootIndex_cell (by omega) (q i) (hq i).2.1 hl'.le hr'
        have hgap := root_interior_gap_of_mesh (q i) (by omega) hi (ratioRootIndex (by omega) (q i) x).val hj
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hcell.1)]; linarith [hcell.2]
      have hv : Tendsto v l (𝓝 x) := by
        have hdiv : Tendsto (fun i => ((N i : ℝ) * (u i - v i)) / N i) l (𝓝 0) := (he x hxoo hx0).div_atTop hNlim
        simpa only [sub_zero] using (hu.sub hdiv).congr fun i => by
          have hNi : (N i : ℝ) ≠ 0 := by exact_mod_cast (hN i).ne'
          field_simp; ring
      have hprod := (ratio_scaled_ell_tendsto hc hxoo hx0 u v (fun i => (N i : ℝ)) hu hv (he x hxoo hx0)).mul (hρ x hxoo)
      rw [show g x = ratioEllPrime c x * E x * w x from indicator_of_mem hx _]
      refine hprod.congr' ?_
      filter_upwards [hfirst.eventually (gt_mem_nhds hxoo.1), hlast.eventually (lt_mem_nhds hxoo.2)] with i hl' hr'
      obtain ⟨hj, hcell⟩ := ratio_rootIndex_cell (by omega) (q i) (hq i).2.1 hl'.le hr'
      let idx : Fin (k i) := ⟨(ratioRootIndex (by omega) (q i) x).val, by omega⟩
      have hjcast : idx.castSucc = ratioRootIndex (by omega) (q i) x := Fin.ext rfl
      have hcell' : q i idx.castSucc ≤ x ∧ x < q i idx.succ := hcell
      dsimp only [F, u, v]; rw [ratio_interiorTest_eq_density (hq i) (hs i) _ idx hcell', hjcast]
    · have heq (i : ι) : F i x = 0 := ratio_interiorTest_outside (hq i) _ (by
        by_cases hlo : x < -Real.pi
        · exact Or.inl (hlo.trans ((hq i).1 0).1)
        · exact Or.inr (((hq i).1 (Fin.last (k i))).2.le.trans (le_of_lt (lt_of_not_ge fun h => hx ⟨le_of_not_gt hlo, h⟩))))
      simpa only [g, heq, indicator_of_notMem hx] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
  have hInt := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) hpoint
  rw [integral_indicator measurableSet_Icc] at hInt
  have hlastTerm : Tendsto (fun i => ratioEll c (q i (Fin.last (k i))) - ratioEll c (a i (Fin.last (k i)))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hshift, hNlim.eventually (eventually_ge_atTop (2 * C)),
      (tendsto_const_nhds.div_atTop hNlim : Tendsto (fun i => L / (N i : ℝ)) l (𝓝 0)).eventually (gt_mem_nhds hε)] with i hi hiN hLi
    have hb := ratio_scaled_root_log_bound hc (hN i) hC hiN ((hq i).1 (Fin.last (k i))) (ha i (Fin.last (k i))) (hi (Fin.last (k i)))
    have hNp : (0 : ℝ) < N i := Nat.cast_pos.2 (hN i)
    rw [abs_mul, abs_of_pos hNp] at hb; rw [Real.dist_eq, sub_zero]
    change (N i : ℝ) * |ratioEll c (q i (Fin.last (k i))) - ratioEll c (a i (Fin.last (k i)))| ≤ L at hb
    exact ((le_div_iff₀ hNp).2 (by nlinarith only [hb])).trans_lt hLi
  have hi (i : ι) : (∫ x, F i x) = ∑ j : Fin (k i), (ratioEll c (q i j.castSucc) - ratioEll c (a i j.castSucc)) := by
    unfold F ratioInteriorTest
    rw [integral_finsetSum _ fun _ _ => (integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgap := sub_pos.2 ((hq i).2.1 (show j.castSucc < j.succ by change j.val < j.val + 1; omega))
    have hNp : (N i : ℝ) ≠ 0 := by exact_mod_cast (hN i).ne'
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul, max_eq_left hgap.le]
    field_simp [hgap.ne', hNp]
  simpa only [add_zero] using (hInt.add hlastTerm).congr fun i => by rw [hi i, Fin.sum_univ_castSucc]

-- Section 4: Positive roots, central scaling, and odd Wallis midpoint limit

private noncomputable def ratioPositiveRoot (N : ℕ) (h4 : 4 ∣ N) (p : Fin (N / 2) → ℝ) (j : Fin (N / 4)) : ℝ :=
  p ⟨N / 4 + j.val, by obtain ⟨z, hz⟩ := h4; omega⟩

private lemma ratio_positiveRoot_pos {N : ℕ} (h4 : 4 ∣ N) {p : Fin (N / 2) → ℝ} (hp : p ∈ S_n (N / 2)) (j : Fin (N / 4)) :
    0 < ratioPositiveRoot N h4 p j := by
  let i : Fin (N / 2) := ⟨N / 4 + j.val, by obtain ⟨z, hz⟩ := h4; omega⟩
  have h := hp.2.1 (show Fin.rev i < i by change (Fin.rev i).val < i.val; simp only [Fin.val_rev]; dsimp [i]; obtain ⟨z, hz⟩ := h4; omega)
  rw [show p (Fin.rev i) = -p i from hp.2.2 i] at h; change 0 < p i; linarith

private lemma ratio_positiveRoot_lower {N : ℕ} (h4 : 4 ∣ N) {p : Fin (N / 2) → ℝ} (hp : p ∈ S_n (N / 2))
    (hn : 0 < N / 2) {M : ℝ} (hupper : ∀ x ∈ Icc (-Real.pi) Real.pi, rootStepDensity N (N / 2) p hp hn (by omega) x ≤ M)
    (j : Fin (N / 4)) : (j.val : ℝ) + 1 / 2 ≤ (M * N) * ratioPositiveRoot N h4 p j := by
  have hstep (k : ℕ) (hk : k + 1 < N / 2) : 1 ≤ (M * N) * (p ⟨k + 1, hk⟩ - p ⟨k, by omega⟩) := by
    have := root_spacing_lower_at hp hn (by omega) hupper k hk; nlinarith only [this]
  have hpair : p ⟨N / 4 - 1, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ = -p ⟨N / 4, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ := by
    have he : Fin.rev (⟨N / 4, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ : Fin (N / 2)) = ⟨N / 4 - 1, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; obtain ⟨z, hz⟩ := h4; have := j.isLt; omega)
    simpa only [he] using hp.2.2 ⟨N / 4, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩
  have hcentral := hstep (N / 4 - 1) (by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega)
  have hidx : (⟨N / 4 - 1 + 1, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ : Fin (N / 2)) = ⟨N / 4, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ :=
    Fin.ext (by change N / 4 - 1 + 1 = N / 4; have := j.isLt; omega)
  rw [hidx, hpair] at hcentral
  have hmono : Monotone (fun i : Fin (N / 2) => (M * N) * p i - (i.val : ℝ)) := by
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hst' : Monotone (fun i : Fin (n' + 1) => (M * N) * p (Fin.cast hn'.symm i) - (i.val : ℝ)) :=
      Fin.monotone_iff_le_succ.2 fun i => by
        have h := hstep i.val (by omega)
        have h1 : Fin.cast hn'.symm i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
        have h0 : Fin.cast hn'.symm i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [h1, h0]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; linarith
    intro a b hab; simpa using hst' (show Fin.cast hn' a ≤ Fin.cast hn' b from hab)
  have hdiff := hmono (show (⟨N / 4, by obtain ⟨z, hz⟩ := h4; have := j.isLt; omega⟩ : Fin (N / 2)) ≤ ⟨N / 4 + j.val, by obtain ⟨z, hz⟩ := h4; omega⟩ by
    change N / 4 ≤ N / 4 + j.val; omega)
  simp only [Nat.cast_add] at hdiff; unfold ratioPositiveRoot; nlinarith only [hcentral, hdiff]

private lemma ratio_full_positive_rank_scaling {Δ : ℝ} (hΔ : Δ < -1)
    (N : ℕ → ℕ) (h4 : ∀ i, 4 ∣ N i) (hN : ∀ i, 0 < N i) (p : ∀ i, Fin (N i / 2) → ℝ) (hp : ∀ i, p i ∈ S_n (N i / 2))
    (hNlim : Tendsto (fun i => (N i : ℝ)) atTop atTop)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2) (p i) (hp i) (by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega) (by omega)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2) (p i) (hp i)
      (by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega) (by omega) x - rho Δ x) (hb i)) atTop (𝓝 0))
    (k : ℕ) (hk : ∀ i, k < N i / 4) :
    Tendsto (fun i => (N i : ℝ) * ratioPositiveRoot (N i) (h4 i) (p i) ⟨k, hk i⟩) atTop (𝓝 (((k : ℝ) + 1 / 2) / rho Δ 0)) := by
  have hnP (i : ℕ) : 0 < N i / 2 := by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega
  have hcount (i : ℕ) : N i = 2 * (N i / 2 + 0) := by obtain ⟨z, hz⟩ := h4 i; omega
  obtain ⟨mρ, hmρ, hmesh⟩ := eventually_rootPartition_gap_le hΔ 0 N (fun i => N i / 2) p hp hnP (fun i => by omega) hcount hb hlim
  revert hk
  induction k with
  | zero =>
    intro hk
    have hpair (i : ℕ) : p i ⟨N i / 4 - 1, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ = -ratioPositiveRoot (N i) (h4 i) (p i) ⟨0, hk i⟩ := by
      have he : Fin.rev (⟨N i / 4, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ : Fin (N i / 2)) = ⟨N i / 4 - 1, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; obtain ⟨z, hz⟩ := h4 i; have := hk i; omega)
      simpa only [he, ratioPositiveRoot, Nat.add_zero] using (hp i).2.2 ⟨N i / 4, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩
    have hzero : Tendsto (fun i => ratioPositiveRoot (N i) (h4 i) (p i) ⟨0, hk i⟩) atTop (𝓝 0) := by
      have hd : Tendsto (fun i => (1 / mρ) / (N i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNlim
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hmesh, hd.eventually (gt_mem_nhds hε)] with i hi hdi
      have hgap := root_interior_gap_of_mesh (p i) (hnP i) hi (N i / 4 - 1) (by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega)
      have hidx : (⟨N i / 4 - 1 + 1, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ : Fin (N i / 2)) = ⟨N i / 4 + 0, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ :=
        Fin.ext (by change N i / 4 - 1 + 1 = N i / 4 + 0; have := hk i; omega)
      rw [hidx, hpair i] at hgap
      rw [Real.dist_eq, sub_zero, abs_of_pos (ratio_positiveRoot_pos (h4 i) (hp i) ⟨0, hk i⟩)]
      have hbd : 2 * (2 * (0 : ℕ) + 1 : ℝ) / (mρ * (N i : ℝ)) = 2 * ((1 / mρ) / (N i : ℝ)) := by norm_num; ring
      change ratioPositiveRoot (N i) (h4 i) (p i) ⟨0, hk i⟩ - -ratioPositiveRoot (N i) (h4 i) (p i) ⟨0, hk i⟩ ≤ _ at hgap
      rw [hbd] at hgap; linarith
    have hgap := ratio_gap_tendsto_at_zero hΔ N (fun i => N i / 2) p hp hnP (fun i => by omega) hb hlim
      (fun i => ⟨N i / 4 - 1, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩)
      (fun i => by change N i / 4 - 1 + 1 < N i / 2; obtain ⟨z, hz⟩ := h4 i; have := hk i; omega)
      (by simpa only [hpair, neg_zero] using hzero.neg)
    have hidx (i : ℕ) : (⟨N i / 4 - 1 + 1, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ : Fin (N i / 2)) =
        ⟨N i / 4 + 0, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ := Fin.ext (by change N i / 4 - 1 + 1 = N i / 4 + 0; have := hk i; omega)
    simp_rw [hidx, hpair] at hgap
    refine ((hgap.div_const 2).congr fun i => by unfold ratioPositiveRoot; ring).trans_eq ?_
    congr 1; simp; ring
  | succ k ih =>
    intro hk
    have hklow (i : ℕ) : k < N i / 4 := by have := hk i; omega
    have hprev := ih hklow
    have hzero : Tendsto (fun i => ratioPositiveRoot (N i) (h4 i) (p i) ⟨k, hklow i⟩) atTop (𝓝 0) :=
      (hprev.div_atTop hNlim).congr fun i => mul_div_cancel_left₀ _ (by exact_mod_cast (hN i).ne')
    have hgap := ratio_gap_tendsto_at_zero hΔ N (fun i => N i / 2) p hp hnP (fun i => by omega) hb hlim
      (fun i => ⟨N i / 4 + k, by obtain ⟨z, hz⟩ := h4 i; have := hklow i; omega⟩)
      (fun i => by change N i / 4 + k + 1 < N i / 2; obtain ⟨z, hz⟩ := h4 i; have := hk i; omega) hzero
    refine ((hprev.add hgap).congr fun i => by
      have hidx : (⟨N i / 4 + k + 1, by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ : Fin (N i / 2)) =
          ⟨N i / 4 + (k + 1), by obtain ⟨z, hz⟩ := h4 i; have := hk i; omega⟩ := Fin.ext rfl
      unfold ratioPositiveRoot; rw [hidx]; ring).trans_eq ?_
    congr 1; push_cast; ring

private noncomputable def ratioMidpointLog (c : ℝ) (N : ℕ) (h4 : 4 ∣ N) (p : Fin (N / 2) → ℝ) (s : ℕ) (j : Fin (N / 4 - s - 1)) : ℝ :=
  let x := ratioPositiveRoot N h4 p ⟨j.val, by have := j.isLt; omega⟩
  let y := ratioPositiveRoot N h4 p ⟨j.val + 1, by have := j.isLt; omega⟩
  2 * ratioEll c ((x + y) / 2) - ratioEll c x - ratioEll c y

private lemma ratio_source_midpoint_limit {Δ c : ℝ} (hΔ : Δ < -1) (hc : 2 < c)
    (s : ℕ) (N : ℕ → ℕ) (h4 : ∀ i, 4 ∣ N i) (hN : ∀ i, 0 < N i) (p : ∀ i, Fin (N i / 2) → ℝ) (hp : ∀ i, p i ∈ S_n (N i / 2))
    (hNlim : Tendsto (fun i => (N i : ℝ)) atTop atTop)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2) (p i) (hp i) (by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega) (by omega)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2) (p i) (hp i)
      (by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega) (by omega) x - rho Δ x) (hb i)) atTop (𝓝 0)) :
    Tendsto (fun i => Real.exp (∑ j : Fin (N i / 4 - s - 1), ratioMidpointLog c (N i) (h4 i) (p i) s j)) atTop (𝓝 (2 / Real.pi)) := by
  let t := fun i => N i / 4 - s - 1
  let v : ℕ → ℕ → ℝ := fun i k => if hk : k < t i then ratioMidpointLog c (N i) (h4 i) (p i) s ⟨k, hk⟩ else 0
  have hnP (i : ℕ) : 0 < N i / 2 := by obtain ⟨z, hz⟩ := h4 i; have := hN i; omega
  have hcount (i : ℕ) : N i = 2 * (N i / 2 + 0) := by obtain ⟨z, hz⟩ := h4 i; omega
  obtain ⟨mρ, hmρ, hmesh⟩ := eventually_rootPartition_gap_le hΔ 0 N (fun i => N i / 2) p hp hnP (fun i => by omega) hcount hb hlim
  let D := 2 / mρ
  have hD : 0 ≤ D := div_nonneg zero_le_two hmρ.le
  obtain ⟨M, hM, hupper⟩ := ratio_density_eventually_bounded hΔ (fun i => rootStepDensity (N i) (N i / 2) (p i) (hp i) (hnP i) (by omega)) hb hlim
  obtain ⟨B, hB, hprofile⟩ := ratio_midpoint_log_bound hc
  have hbound : ∀ᶠ i in atTop, ∀ k, ‖v i k‖ ≤ (B * (2 * M * D) ^ 2) / ((k : ℝ) + 1) ^ 2 := by
    filter_upwards [hmesh, hupper] with i hiMesh hiUpper k
    by_cases hk : k < t i
    · let j : Fin (N i / 4) := ⟨k, by dsimp [t] at hk; omega⟩
      let j' : Fin (N i / 4) := ⟨k + 1, by dsimp [t] at hk; omega⟩
      let a := ratioPositiveRoot (N i) (h4 i) (p i) j
      let b := ratioPositiveRoot (N i) (h4 i) (p i) j'
      have ha := ratio_positiveRoot_pos (h4 i) (hp i) j
      have hbpi : b < Real.pi := ((hp i).1 _).2
      have hab : a ≤ b := (hp i).2.1.monotone (by change N i / 4 + k ≤ N i / 4 + (k + 1); omega)
      have hgap : b - a ≤ D / N i := (root_interior_gap_of_mesh (p i) (hnP i) hiMesh (N i / 4 + k)
        (by obtain ⟨z, hz⟩ := h4 i; dsimp [t] at hk; omega)).trans_eq (by dsimp [D]; norm_num; ring)
      have hrank := ratio_positiveRoot_lower (h4 i) (hp i) (hnP i) hiUpper j
      have hNp : (0 : ℝ) < N i := Nat.cast_pos.2 (hN i)
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hrank' : (k : ℝ) + 1 ≤ 2 * (M * N i) * a := by nlinarith only [hrank, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hgap' : (b - a) * (N i : ℝ) ≤ D := (le_div_iff₀ hNp).1 hgap
      have h1 := mul_le_mul_of_nonneg_right hrank' (sub_nonneg.2 hab)
      have h2 := mul_le_mul_of_nonneg_left hgap' (mul_nonneg (mul_nonneg zero_le_two hM) ha.le)
      have hratio : (b - a) / a ≤ (2 * M * D) / ((k : ℝ) + 1) := (div_le_div_iff₀ ha hkpos).2 (by nlinarith only [h1, h2])
      have hsq : ((b - a) / a) ^ 2 ≤ ((2 * M * D) / ((k : ℝ) + 1)) ^ 2 :=
        (sq_le_sq₀ (div_nonneg (sub_nonneg.2 hab) ha.le) (by positivity)).2 hratio
      rw [show v i k = ratioMidpointLog c (N i) (h4 i) (p i) s ⟨k, hk⟩ from dite_eq_left hk, Real.norm_eq_abs]
      exact (hprofile a b ha hab hbpi).trans ((mul_le_mul_of_nonneg_left hsq hB).trans_eq (by rw [div_pow, ← mul_div_assoc]))
    · rw [show v i k = 0 from dite_eq_right hk, norm_zero]; positivity
  have hpoint (k : ℕ) : Tendsto (fun i => v i k) atTop (𝓝 (Real.log (ratioWallisFactor k))) := by
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (show ∀ᶠ i in atTop, k < t i by
      filter_upwards [hNlim.eventually (eventually_ge_atTop (((4 * (k + s + 2) : ℕ) : ℝ)))] with i hi
      have hnat : 4 * (k + s + 2) ≤ N i := by exact_mod_cast hi
      dsimp [t]; obtain ⟨z, hz⟩ := h4 i; omega)
    let T := fun i : ℕ => i₀ + i
    have hT : Tendsto T atTop atTop := tendsto_atTop.2 fun a => eventually_atTop.2 ⟨a, fun b hb => by dsimp [T]; omega⟩
    have hkT (i : ℕ) : k < t (T i) := hi₀ (T i) (by dsimp [T]; omega)
    have hkX (i : ℕ) : k < N (T i) / 4 := by have := hkT i; dsimp [t] at this; omega
    have hkY (i : ℕ) : k + 1 < N (T i) / 4 := by have := hkT i; dsimp [t] at this; omega
    have hX := ratio_full_positive_rank_scaling hΔ (fun i => N (T i)) (fun i => h4 (T i)) (fun i => hN (T i))
      (fun i => p (T i)) (fun i => hp (T i)) (hNlim.comp hT) (fun i => hb (T i)) (hlim.comp hT) k hkX
    have hY : Tendsto (fun i => (N (T i) : ℝ) * ratioPositiveRoot (N (T i)) (h4 (T i)) (p (T i)) ⟨k + 1, hkY i⟩) atTop
        (𝓝 (((k : ℝ) + 3 / 2) / rho Δ 0)) := by
      convert ratio_full_positive_rank_scaling hΔ (fun i => N (T i)) (fun i => h4 (T i)) (fun i => hN (T i))
        (fun i => p (T i)) (fun i => hp (T i)) (hNlim.comp hT) (fun i => hb (T i)) (hlim.comp hT) (k + 1) hkY using 1
      push_cast; ring
    have hvTail : Tendsto (fun i => v (T i) k) atTop (𝓝 (Real.log (ratioWallisFactor k))) :=
      (ratio_half_integer_midpoint_log_tendsto hc (rho_pos hΔ 0) k (fun i => (N (T i) : ℝ)) (fun i => by exact_mod_cast (hN (T i)).ne')
        (hNlim.comp hT) _ _ (fun i => (hp (T i)).1 _) (fun i => (hp (T i)).1 _)
        (fun i => ratio_positiveRoot_pos (h4 (T i)) (hp (T i)) _) (fun i => ratio_positiveRoot_pos (h4 (T i)) (hp (T i)) _) hX hY).congr
        fun i => by rw [show v (T i) k = ratioMidpointLog c (N (T i)) (h4 (T i)) (p (T i)) s ⟨k, hkT i⟩ from dite_eq_left (hkT i)]; rfl
    exact (tendsto_add_atTop_iff_nat i₀).1 (by simpa only [T, add_comm] using hvTail)
  have ht := ratio_wallis_limit_of_log_bounds t v (B * (2 * M * D) ^ 2) hpoint (fun i k hk => dite_eq_right (not_lt.2 hk)) hbound
  exact ht.congr fun i => by congr 1; rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => dite_eq_left j.isLt

-- Section 5: Zero-root prefactor & exact finite factorizations

private noncomputable def ratioZeroCoefficient {n : ℕ} (Δ c : ℝ) (N : ℕ) (q : Fin n → ℝ) (l : Fin n) : ℝ :=
  2 + c ^ 2 * ((N : ℝ) - 1) + c ^ 2 * ∑ j ∈ univ.erase l, d1Theta Δ 0 (q j)

private lemma ratio_odd_A_tendsto {ι : Type*} {f : Filter ι} {Δ : ℝ} (hΔ : Δ < -1)
    (c : ℝ) (r : ℕ) (N n : ι → ℕ) (q : ∀ i, Fin (n i) → ℝ) (hq : ∀ i, q i ∈ S_n (n i))
    (hn : ∀ i, 0 < n i) (hs : ∀ i, 2 * n i ≤ N i) (hcount : ∀ i, N i = 2 * (n i + r))
    (hNlim : Tendsto (fun i => (N i : ℝ)) f atTop)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (n i) (q i) (hq i) (hn i) (hs i) (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (n i) (q i) (hq i) (hn i) (hs i) x - rho Δ x) (hb i)) f (𝓝 0))
    (l : ∀ i, Fin (n i)) (hl : ∀ i, q i (l i) = 0) :
    Tendsto (fun i => ratioZeroCoefficient Δ c (N i) (q i) (l i) / (2 * N i)) f (𝓝 (c ^ 2 * Real.pi * rho Δ 0)) := by
  have hweak := theorem26_sums_of_pos hΔ r N n q hq hn hs hcount hNlim hb hlim (d1Theta Δ 0)
    ((continuous_d1Theta_pair hΔ).comp (continuous_const.prodMk continuous_id))
  have hcb : 2 * Real.pi * rho Δ 0 = 1 + ∫ x in (-Real.pi)..Real.pi, d1Theta Δ 0 x * rho Δ x :=
    rho_isCBESolution hΔ 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have ht := (((tendsto_const_nhds (x := (1 : ℝ))).add hweak).const_mul (c ^ 2 / 2)).add
    ((tendsto_inv_atTop_zero.comp hNlim).const_mul ((2 - c ^ 2 - c ^ 2 * d1Theta Δ 0 0) / 2))
  rw [show c ^ 2 / 2 * (1 + ∫ x in (-Real.pi)..Real.pi, d1Theta Δ 0 x * rho Δ x) +
      ((2 - c ^ 2 - c ^ 2 * d1Theta Δ 0 0) / 2) * 0 = c ^ 2 * Real.pi * rho Δ 0 by rw [← hcb]; ring] at ht
  refine ht.congr fun i => ?_
  have hN : (N i : ℝ) ≠ 0 := by exact_mod_cast (show N i ≠ 0 by have := hn i; have := hs i; omega)
  have he := sum_erase_add (s := (univ : Finset (Fin (n i)))) (fun j => d1Theta Δ 0 (q i j)) (mem_univ (l i))
  rw [hl i] at he
  have he' : (∑ j ∈ univ.erase (l i), d1Theta Δ 0 (q i j)) = (∑ j, d1Theta Δ 0 (q i j)) - d1Theta Δ 0 0 := by linarith
  dsimp only [Function.comp_def]; unfold ratioZeroCoefficient; rw [he']; field_simp [hN]; ring

private lemma ratio_even_quotient_split {m n s : ℕ} (hcount : s + n + s = m)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {c : ℝ} (hc : 2 < c) (hp : p ∈ S_n m) (hq : q ∈ S_n n) :
    eigenvalueRegular c q / eigenvalueRegular c p =
      (((∏ j : Fin n, ‖M c (z (q j))‖ / ‖M c (z (p ⟨j.val + s, by omega⟩))‖) *
        ((∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) ^ 2)⁻¹ : ℝ) : ℂ) := by
  subst m
  have hsym (j : Fin (s + n + s)) : ‖M c (z (p (Fin.rev j)))‖ = ‖M c (z (p j))‖ := by
    rw [show p (Fin.rev j) = -p j from hp.2.2 j, ratio_M_neg, Complex.norm_conj]
  have hR : (∏ j : Fin s, ‖M c (z (p ⟨s + n + j.val, by omega⟩))‖) = ∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖ :=
    (prod_congr rfl fun j _ => by
      simp only [Fin.revPerm_apply]; rw [← hsym ⟨(Fin.rev j).val, by omega⟩]; congr 4; exact Fin.ext (by simp only [Fin.val_rev]; omega)).trans
      (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin s)) fun j => ‖M c (z (p ⟨j.val, by omega⟩))‖)
  have hP : (∏ j, ‖M c (z (p j))‖) =
      (∏ j : Fin n, ‖M c (z (p ⟨j.val + s, by omega⟩))‖) * (∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) ^ 2 := by
    have h1 : (∏ j, ‖M c (z (p j))‖) = (∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) *
        (∏ j : Fin n, ‖M c (z (p ⟨s + j.val, by omega⟩))‖) * ∏ j : Fin s, ‖M c (z (p ⟨s + n + j.val, by omega⟩))‖ := by
      rw [Fin.prod_univ_add, Fin.prod_univ_add]; rfl
    have h2 : (∏ j : Fin n, ‖M c (z (p ⟨s + j.val, by omega⟩))‖) = ∏ j : Fin n, ‖M c (z (p ⟨j.val + s, by omega⟩))‖ :=
      prod_congr rfl fun j _ => by congr 4; exact Fin.ext (Nat.add_comm _ _)
    rw [h1, hR, h2]; ring
  rw [ratio_eigenvalueRegular hc hq, ratio_eigenvalueRegular hc hp, hP]
  push_cast; rw [prod_div_distrib]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma ratio_odd_quotient_factors {c : ℝ} (hc : 2 < c) (s N : ℕ) (h4 : 4 ∣ N)
    (hr : 2 * s + 1 ≤ N / 2) (hn : 0 < N / 2 - (2 * s + 1))
    (p : Fin (N / 2) → ℝ) (hp : p ∈ S_n (N / 2))
    (q : Fin (N / 2 - (2 * s + 1)) → ℝ) (hq : q ∈ S_n (N / 2 - (2 * s + 1)))
    (l : Fin (N / 2 - (2 * s + 1))) (hl : q l = 0) :
    eigenvalueZero N c q l / eigenvalueRegular c p =
      (((ratioZeroCoefficient (anisotropy c) c N q l / (2 * N)) *
        ((N : ℝ) * ‖M c (z (ratioPositiveRoot N h4 p ⟨0, by obtain ⟨z, hz⟩ := h4; omega⟩))‖⁻¹) *
        (‖M c (z (p ⟨s, by omega⟩))‖ * (∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) ^ 2)⁻¹ *
        Real.exp (∑ j : Fin (N / 4 - s - 1), ratioMidpointLog c N h4 p s j) *
        Real.exp (∑ j, (ratioEll c (q j) - ratioEll c (alignedRoot N (2 * s + 1) hr p j))) : ℝ) : ℂ) := by
  let m := N / 4; let t := N / 4 - s - 1
  have hm : 0 < m := by dsimp [m]; obtain ⟨z, hz⟩ := h4; omega
  have hNcount : 2 * m = N / 2 := by dsimp [m]; obtain ⟨z, hz⟩ := h4; omega
  have hmt : t + 1 + s = m := by dsimp [m, t]; obtain ⟨z, hz⟩ := h4; omega
  have hqcount : 2 * t + 1 = N / 2 - (2 * s + 1) := by omega
  have href (j : Fin (N / 2)) : ratioEll c (p (Fin.rev j)) = ratioEll c (p j) := by
    rw [show p (Fin.rev j) = -p j from hp.2.2 j, ratio_ell_neg]
  let f : Fin m → ℝ := fun j => ratioEll c (ratioPositiveRoot N h4 p j)
  let g : Fin t → ℝ := fun j => ratioEll c ((ratioPositiveRoot N h4 p ⟨j.val, by omega⟩ + ratioPositiveRoot N h4 p ⟨j.val + 1, by omega⟩) / 2)
  have hP : (∑ j, ratioEll c (p j)) = 2 * ∑ j, f j := by
    have hleft : (∑ j : Fin m, ratioEll c (p ⟨j.val, by omega⟩)) = ∑ j : Fin m, f j :=
      (sum_congr rfl fun j _ => by
        simp only [Fin.revPerm_apply, f, ratioPositiveRoot]
        rw [← href ⟨m + (Fin.rev j).val, by omega⟩]; congr 2; exact Fin.ext (by simp only [Fin.val_rev]; omega)).trans
        (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) f)
    have hmid : (∑ j : Fin m, ratioEll c (p ⟨j.val + m, by omega⟩)) = ∑ j : Fin m, f j :=
      sum_congr rfl fun j _ => by congr 2; exact Fin.ext (Nat.add_comm _ _)
    have hs := sum_fin_split_block (m := N / 2) (a := m) (n := m) (b := 0) (by omega) (fun j => ratioEll c (p j))
    simp only [Fin.sum_univ_zero, add_zero] at hs; rw [hmid, hleft] at hs; linarith only [hs]
  have hA : (∑ j, ratioEll c (alignedRoot N (2 * s + 1) hr p j)) = 2 * ∑ j, g j := by
    have hrev : Fin.rev (⟨t, by omega⟩ : Fin (N / 2 - (2 * s + 1))) = ⟨t, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hzero : alignedRoot N (2 * s + 1) hr p ⟨t, by omega⟩ = 0 := by
      have h := alignedRoot_rev hr hp ⟨t, by omega⟩; rw [hrev] at h; linarith
    have hmid (j : Fin t) : alignedRoot N (2 * s + 1) hr p ⟨t + 1 + j.val, by omega⟩ =
        (ratioPositiveRoot N h4 p ⟨j.val, by omega⟩ + ratioPositiveRoot N h4 p ⟨j.val + 1, by omega⟩) / 2 := by
      have hodd : (2 * s + 1) % 2 ≠ 0 := by omega
      simp only [alignedRoot, ite_eq_right hodd]
      have h0 : (⟨t + 1 + j.val + (2 * s + 1 - 1) / 2, by omega⟩ : Fin (N / 2)) = ⟨m + j.val, by omega⟩ :=
        Fin.ext (by change t + 1 + j.val + (2 * s + 1 - 1) / 2 = m + j.val; omega)
      have h1 : (⟨t + 1 + j.val + (2 * s + 1 + 1) / 2, by omega⟩ : Fin (N / 2)) = ⟨m + (j.val + 1), by omega⟩ :=
        Fin.ext (by change t + 1 + j.val + (2 * s + 1 + 1) / 2 = m + (j.val + 1); omega)
      rw [h0, h1]; rfl
    have hleft : (∑ j : Fin t, ratioEll c (alignedRoot N (2 * s + 1) hr p ⟨j.val, by omega⟩)) =
        ∑ j : Fin t, ratioEll c (alignedRoot N (2 * s + 1) hr p ⟨t + 1 + j.val, by omega⟩) :=
      (sum_congr rfl fun j _ => by
        simp only [Fin.revPerm_apply]
        rw [← (show ratioEll c (alignedRoot N (2 * s + 1) hr p (Fin.rev ⟨t + 1 + (Fin.rev j).val, by omega⟩)) =
            ratioEll c (alignedRoot N (2 * s + 1) hr p ⟨t + 1 + (Fin.rev j).val, by omega⟩) by rw [alignedRoot_rev hr hp, ratio_ell_neg])]
        congr 2; exact Fin.ext (by simp only [Fin.val_rev]; omega)).trans
        (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin t)) fun j => ratioEll c (alignedRoot N (2 * s + 1) hr p ⟨t + 1 + j.val, by omega⟩))
    have hs := sum_fin_split_block (m := N / 2 - (2 * s + 1)) (a := t) (n := 1) (b := t) (by omega)
      (fun j => ratioEll c (alignedRoot N (2 * s + 1) hr p j))
    simp only [Fin.sum_univ_one, Fin.val_zero, hzero, ratio_ell_zero, zero_add] at hs
    rw [hleft] at hs; simp_rw [hmid] at hs; linarith only [hs]
  have hlogCorr : (∑ j, ratioEll c (alignedRoot N (2 * s + 1) hr p j)) - (∑ j, ratioEll c (p j)) =
      (∑ j : Fin t, ratioMidpointLog c N h4 p s j) - f ⟨0, hm⟩ - ratioEll c (p ⟨s, by omega⟩) -
        2 * ∑ j : Fin s, ratioEll c (p ⟨j.val, by omega⟩) := by
    let F : Fin (t + 1) → ℝ := fun j => f ⟨j.val, by omega⟩
    have h₀ := Fin.sum_univ_succ F; have h₁ := Fin.sum_univ_castSucc F
    have hs := sum_fin_split_block (m := m) (a := t + 1) (n := s) (b := 0) (by omega) f
    simp only [Fin.sum_univ_zero, add_zero] at hs
    have hft : f ⟨t, by omega⟩ = ratioEll c (p ⟨s, by omega⟩) := by
      have hidx : Fin.rev (⟨m + t, by omega⟩ : Fin (N / 2)) = ⟨s, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
      change ratioEll c (p ⟨m + t, by omega⟩) = _; rw [← href ⟨m + t, by omega⟩, hidx]
    have htail : (∑ j : Fin s, f ⟨j.val + (t + 1), by omega⟩) = ∑ j : Fin s, ratioEll c (p ⟨j.val, by omega⟩) :=
      (sum_congr rfl fun j _ => by
        simp only [Fin.revPerm_apply]
        have hidx : Fin.rev (⟨m + (j.val + (t + 1)), by omega⟩ : Fin (N / 2)) = ⟨(Fin.rev j).val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        change ratioEll c (p ⟨m + (j.val + (t + 1)), by omega⟩) = _; rw [← href ⟨m + (j.val + (t + 1)), by omega⟩, hidx]).trans
        (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin s)) fun j => ratioEll c (p ⟨j.val, by omega⟩))
    have hmidSum : (∑ j : Fin t, ratioMidpointLog c N h4 p s j) =
        2 * (∑ j, g j) - (∑ j : Fin t, f ⟨j.val, by omega⟩) - ∑ j : Fin t, f ⟨j.val + 1, by omega⟩ := by
      change (∑ j : Fin t, (2 * g j - f ⟨j.val, by omega⟩ - f ⟨j.val + 1, by omega⟩)) = _
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    change (∑ j, f j) = (∑ j : Fin s, f ⟨j.val + (t + 1), by omega⟩) + ∑ j : Fin (t + 1), F j at hs
    change (∑ j : Fin (t + 1), F j) = f ⟨0, hm⟩ + ∑ j : Fin t, f ⟨j.val + 1, by omega⟩ at h₀
    change (∑ j : Fin (t + 1), F j) = (∑ j : Fin t, f ⟨j.val, by omega⟩) + f ⟨t, by omega⟩ at h₁
    rw [hA, hP, hmidSum]; rw [hft] at h₁; rw [htail] at hs; linarith only [h₀, h₁, hs]
  have hfullQ : (∏ j ∈ univ.erase l, ‖M c (z (q j))‖) = ∏ j, ‖M c (z (q j))‖ := by
    simpa only [hl, z_zero, M, sub_self, div_zero, sub_zero, norm_one, mul_one] using
      prod_erase_mul univ (fun j => ‖M c (z (q j))‖) (mem_univ l)
  have hbulk : (∏ j, ‖M c (z (q j))‖) / (∏ j, ‖M c (z (p j))‖) =
      Real.exp (∑ j, (ratioEll c (q j) - ratioEll c (alignedRoot N (2 * s + 1) hr p j))) *
        Real.exp ((∑ j, ratioEll c (alignedRoot N (2 * s + 1) hr p j)) - ∑ j, ratioEll c (p j)) := by
    rw [← Real.exp_add, sum_sub_distrib, show ((∑ j, ratioEll c (q j)) - ∑ j, ratioEll c (alignedRoot N (2 * s + 1) hr p j)) +
        ((∑ j, ratioEll c (alignedRoot N (2 * s + 1) hr p j)) - ∑ j, ratioEll c (p j)) =
        (∑ j, ratioEll c (q j)) - ∑ j, ratioEll c (p j) by ring, Real.exp_sub, ratio_exp_sum_ell hc q, ratio_exp_sum_ell hc p]
  have hcorr : Real.exp ((∑ j, ratioEll c (alignedRoot N (2 * s + 1) hr p j)) - ∑ j, ratioEll c (p j)) =
      ‖M c (z (ratioPositiveRoot N h4 p ⟨0, hm⟩))‖⁻¹ *
        (‖M c (z (p ⟨s, by omega⟩))‖ * (∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) ^ 2)⁻¹ *
          Real.exp (∑ j : Fin t, ratioMidpointLog c N h4 p s j) := by
    have hexp2 : Real.exp ((2 : ℝ) * ∑ j : Fin s, ratioEll c (p ⟨j.val, by omega⟩)) =
        (Real.exp (∑ j : Fin s, ratioEll c (p ⟨j.val, by omega⟩))) ^ 2 := by
      rw [two_mul, Real.exp_add, pow_two]
    rw [hlogCorr, Real.exp_sub, Real.exp_sub, Real.exp_sub, ratio_exp_ell hc, ratio_exp_ell hc,
      hexp2, ratio_exp_sum_ell hc (fun j : Fin s => p ⟨j.val, by omega⟩)]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [ratio_eigenvalueZero hc hq l hl, ratio_eigenvalueRegular hc hp, hfullQ]
  have hreal : (ratioZeroCoefficient (anisotropy c) c N q l * ∏ j, ‖M c (z (q j))‖) / (2 * ∏ j, ‖M c (z (p j))‖) =
      (ratioZeroCoefficient (anisotropy c) c N q l / (2 * N)) *
        ((N : ℝ) * ‖M c (z (ratioPositiveRoot N h4 p ⟨0, hm⟩))‖⁻¹) *
        (‖M c (z (p ⟨s, by omega⟩))‖ * (∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) ^ 2)⁻¹ *
        Real.exp (∑ j : Fin t, ratioMidpointLog c N h4 p s j) *
        Real.exp (∑ j, (ratioEll c (q j) - ratioEll c (alignedRoot N (2 * s + 1) hr p j))) := by
    have hdiv : (ratioZeroCoefficient (anisotropy c) c N q l * ∏ j, ‖M c (z (q j))‖) / (2 * ∏ j, ‖M c (z (p j))‖) =
        (ratioZeroCoefficient (anisotropy c) c N q l / 2) * ((∏ j, ‖M c (z (q j))‖) / ∏ j, ‖M c (z (p j))‖) := by ring
    rw [hdiv, hbulk, hcorr]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hn0 : ‖M c (z (ratioPositiveRoot N h4 p ⟨0, hm⟩))‖ ≠ 0 := norm_ne_zero_iff.2 (ratio_M_ne_zero hc _)
    have hn1 : ‖M c (z (p ⟨s, by omega⟩))‖ ≠ 0 := norm_ne_zero_iff.2 (ratio_M_ne_zero hc _)
    have hp0 : (∏ j : Fin s, ‖M c (z (p ⟨j.val, by omega⟩))‖) ≠ 0 := prod_ne_zero_iff.2 fun _ _ => norm_ne_zero_iff.2 (ratio_M_ne_zero hc _)
    field_simp [hN0, hn0, hn1, hp0]
  change (((ratioZeroCoefficient (anisotropy c) c N q l * ∏ j, ‖M c (z (q j))‖ : ℝ) : ℂ) /
      ((2 * ∏ j, ‖M c (z (p j))‖ : ℝ) : ℂ)) = _
  rw [← Complex.ofReal_div]; exact congrArg ((↑) : ℝ → ℂ) hreal

-- Section 6: Unified Section 4 Fourier eigenvalue-ratio limit (both parities)

private lemma ratio_rootIndex_cast {n m : ℕ} (h : n = m) (hn : 0 < n) (hm : 0 < m) (q : Fin m → ℝ) (x : ℝ) :
    Fin.cast h (ratioRootIndex hn (fun j => q (Fin.cast h j)) x) = ratioRootIndex hm q x := by subst m; rfl

private lemma ratio_root_mesh_cast {n m : ℕ} (h : n = m) (hn : 0 < n) (hm : 0 < m) (q : Fin m → ℝ) {d : ℝ}
    (hmesh : ∀ j : Fin (m + 1), rootPartitionPoint m q hm j.succ - rootPartitionPoint m q hm j.castSucc ≤ d) :
    ∀ j : Fin (n + 1), rootPartitionPoint n (fun i => q (Fin.cast h i)) hn j.succ -
      rootPartitionPoint n (fun i => q (Fin.cast h i)) hn j.castSucc ≤ d := by subst m; exact hmesh

section

variable {Δ : ℝ} (hΔ : Δ < -1) (r : ℕ) (N : ℕ → ℕ) (h4 : ∀ i, 4 ∣ N i)
    (hr : ∀ i, r ≤ N i / 2) (hN : ∀ i, 0 < N i) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hp : ∀ i, p i ∈ S_n (N i / 2)) (hq : ∀ i, q i ∈ S_n (N i / 2 - r))
    (hpBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2) (p i))
    (hqBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2 - r) (q i))
    (hNlim : Tendsto (fun i => (N i : ℝ)) atTop atTop)
    (hbp : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hbq : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i)
        (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    {K : ℝ} (hK : 0 ≤ K)
    (hrate : ∀ᶠ i in atTop,
      densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2) (p i) (hp i)
        (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x - rho Δ x) (hbp i) ≤ K / N i ∧
      densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2 - r) (q i) (hq i)
        (hn i) (two_mul_half_sub_le N r i) x - rho Δ x) (hbq i) ≤ K / N i)

include hΔ h4 hr hN hp hq hpBE hqBE hNlim hbp hbq hK hrate

private lemma ratio_bulk_log_limit {c : ℝ} (hc : 2 < c) :
    Tendsto (fun i => ∑ j, (ratioEll c (q i j) - ratioEll c (alignedRoot (N i) r (hr i) (p i) j))) atTop
      (𝓝 ((r : ℝ) * ∫ x in (-Real.pi)..Real.pi, ratioEllPrime c x * tauCont Δ x)) := by
  let Pρ := fun i => rootStepDensity (N i) (N i / 2) (p i) (hp i) (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i)
  let Qρ := fun i => rootStepDensity (N i) (N i / 2 - r) (q i) (hq i) (hn i) (two_mul_half_sub_le N r i)
  have hnormQ : Tendsto (fun i => densityNorm Δ hΔ (fun x => Qρ i x - rho Δ x) (hbq i)) atTop (𝓝 0) :=
    ratio_densityNorm_tendsto_of_rate hΔ N hNlim _ hbq (hrate.mono fun _ h => h.2)
  let E₀ := K / (Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1))
  have herror : ∀ᶠ i in atTop, ∀ x ∈ Icc (-Real.pi) Real.pi, |Pρ i x - rho Δ x| ≤ E₀ / N i ∧ |Qρ i x - rho Δ x| ≤ E₀ / N i := by
    have hw := (density_weight_lower_pos hΔ).le
    filter_upwards [hrate] with i hi x hx
    exact ⟨((abs_le_densityNorm_div hΔ _ (hbp i) hx).trans (div_le_div_of_nonneg_right hi.1 hw)).trans_eq (by dsimp [E₀]; ring),
           ((abs_le_densityNorm_div hΔ _ (hbq i) hx).trans (div_le_div_of_nonneg_right hi.2 hw)).trans_eq (by dsimp [E₀]; ring)⟩
  obtain ⟨B, R, DP, DQ, _, _, _, hDQ, G, hgeom⟩ :=
    eventually_offset_estimates_of_density_rate hΔ r N h4 hr hN hn p q hp hq hNlim (div_nonneg hK (density_weight_lower_pos hΔ).le) herror
  obtain ⟨M, hM, hupper⟩ := ratio_density_eventually_bounded hΔ Qρ hbq hnormQ
  have hU := theorem29_convergence hΔ r N h4 hr hN hn p q hp hq hpBE hqBE hNlim hbp hbq hK hrate
  let k := fun i => N i / 2 - r - 1
  have hk (i : ℕ) : k i + 1 = N i / 2 - r := by dsimp [k]; have := hn i; omega
  let q' : ∀ i, Fin (k i + 1) → ℝ := fun i j => q i (Fin.cast (hk i) j)
  let a' : ∀ i, Fin (k i + 1) → ℝ := fun i j => alignedRoot (N i) r (hr i) (p i) (Fin.cast (hk i) j)
  have hq' (i : ℕ) : q' i ∈ S_n (k i + 1) := mem_S_n_cast (hk i) (hq i)
  have ha' (i : ℕ) (j : Fin (k i + 1)) : a' i j ∈ Ioo (-Real.pi) Real.pi := by
    dsimp [a', alignedRoot]; split
    · exact (hp i).1 _
    · constructor <;> linarith [((hp i).1 ⟨j.val + (r - 1) / 2, by have := hk i; have := j.isLt; have := hr i; omega⟩).1,
        ((hp i).1 ⟨j.val + (r - 1) / 2, by have := hk i; have := j.isLt; have := hr i; omega⟩).2,
        ((hp i).1 ⟨j.val + (r + 1) / 2, by have := hk i; have := j.isLt; have := hr i; omega⟩).1,
        ((hp i).1 ⟨j.val + (r + 1) / 2, by have := hk i; have := j.isLt; have := hr i; omega⟩).2]
  have hs' (i : ℕ) : 2 * (k i + 1) ≤ N i := by rw [hk i]; omega
  have hρcast (i : ℕ) (x : ℝ) : rootStepDensity (N i) (k i + 1) (q' i) (hq' i) (by omega) (hs' i) x = Qρ i x :=
    congrFun (rootStepDensity_cast (hk i) (q i) (hq i) (by omega) (hn i) (hs' i) (by omega)) x
  have hmesh : ∀ᶠ i in atTop, ∀ j : Fin (k i + 1 + 1),
      rootPartitionPoint (k i + 1) (q' i) (by omega) j.succ - rootPartitionPoint (k i + 1) (q' i) (by omega) j.castSucc ≤ DQ / N i :=
    hgeom.mono fun i hi => ratio_root_mesh_cast (hk i) (by omega) (hn i) (q i) hi.meshQ
  have hshift : ∀ᶠ i in atTop, ∀ j, |(N i : ℝ) * (q' i j - a' i j)| ≤ (G : ℝ) * |q' i j| := by
    filter_upwards [hgeom] with i hi j
    change |(N i : ℝ) * (q i (Fin.cast (hk i) j) - alignedRoot (N i) r (hr i) (p i) (Fin.cast (hk i) j))| ≤ _
    rw [← offsetDisplacement_eq_alignedRoot (N i) r (h4 i)]
    have h := hi.pair (Fin.cast (hk i) j) (Fin.rev (Fin.cast (hk i) j))
    rw [offsetDisplacement_rev (h4 i) (hr i) (hp i) (hq i), show q i (Fin.rev _) = -q i _ from (hq i).2.2 _] at h
    have he (x : ℝ) : |x - -x| = 2 * |x| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    rw [he, he] at h; linarith
  have hρpoint (x : ℝ) (hx : x ∈ Ioo (-Real.pi) Real.pi) :
      Tendsto (fun i => rootStepDensity (N i) (k i + 1) (q' i) (hq' i) (by omega) (hs' i) x) atTop (𝓝 (rho Δ x)) := by
    simp_rw [hρcast]
    exact ratio_density_moving_tendsto hΔ Qρ hbq hnormQ (fun _ => x) (fun _ => Ioo_subset_Icc_self hx) tendsto_const_nhds
  have hpred (x : ℝ) (hx : x ∈ Ioo (-Real.pi) Real.pi) (_ : x ≠ 0) :
      Tendsto (fun i => (N i : ℝ) * (q' i (ratioRootIndex (by omega) (q' i) x) - a' i (ratioRootIndex (by omega) (q' i) x)))
        atTop (𝓝 ((r : ℝ) * tauCont Δ x / rho Δ x)) := by
    refine ((hU.tendsto_at (Ioo_subset_Icc_self hx)).div_const (rho Δ x)).congr fun i => ?_
    have hproj : (N i : ℝ) * (q' i (ratioRootIndex (by omega) (q' i) x) - a' i (ratioRootIndex (by omega) (q' i) x)) =
        offsetFunction (N i) r (h4 i) (hr i) (p i) (q i) (hn i) x := by
      change (N i : ℝ) * (q i (Fin.cast (hk i) (ratioRootIndex (by omega) (q' i) x)) -
        alignedRoot (N i) r (hr i) (p i) (Fin.cast (hk i) (ratioRootIndex (by omega) (q' i) x))) = _
      rw [← offsetDisplacement_eq_alignedRoot (N i) r (h4 i), ratio_rootIndex_cast (hk i) (by omega) (hn i) (q i) x,
        ← ratio_offsetFunction_eq_predecessor (h4 i) (hr i) (hn i) (p i) (q i) (hq i)]
    rw [hproj]; field_simp [(rho_pos hΔ x).ne']
  have ht := ratio_logsum_tendsto_of_geometry hc G.property hM N k hN q' a' hq' ha' hs' hNlim
    (fun i => DQ / N i) (tendsto_const_nhds.div_atTop hNlim) (fun _ => div_nonneg hDQ (Nat.cast_nonneg _))
    hmesh hshift (hupper.mono fun i hi x hx => by rw [hρcast]; exact hi x hx) (rho Δ) (fun x => (r : ℝ) * tauCont Δ x / rho Δ x) hρpoint hpred
  have hsum (i : ℕ) : (∑ j, (ratioEll c (q' i j) - ratioEll c (a' i j))) =
      ∑ j, (ratioEll c (q i j) - ratioEll c (alignedRoot (N i) r (hr i) (p i) j)) :=
    Equiv.sum_comp (finCongr (hk i)) (fun j => ratioEll c (q i j) - ratioEll c (alignedRoot (N i) r (hr i) (p i) j))
  have hInt : (∫ x in Icc (-Real.pi) Real.pi, ratioEllPrime c x * ((r : ℝ) * tauCont Δ x / rho Δ x) * rho Δ x) =
      (r : ℝ) * ∫ x in (-Real.pi)..Real.pi, ratioEllPrime c x * tauCont Δ x := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun x _ =>
        show ratioEllPrime c x * ((r : ℝ) * tauCont Δ x / rho Δ x) * rho Δ x = (r : ℝ) * (ratioEllPrime c x * tauCont Δ x) by
          field_simp [(rho_pos hΔ x).ne']),
      integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Icc_eq_integral_Ioc]
  simpa only [hsum, hInt] using ht

theorem ratio_eigenvalue_limit_fourier (hrpos : 1 ≤ r) {c : ℝ} (hc : 2 < c) (hcΔ : anisotropy c = Δ) :
    ∃ S : ℝ,
      Tendsto (PottsDiscontinuity.altTanhPartial (lamOf Δ)) atTop (𝓝 S) ∧
      Tendsto (fun i =>
        (if r % 2 = 0 then eigenvalueRegular c (q i)
         else eigenvalueZero (N i) c (q i) ⟨(N i / 2 - r) / 2, Nat.div_lt_self (hn i) Nat.one_lt_two⟩) /
        eigenvalueRegular c (p i)) atTop
        (𝓝 ((Real.exp (-(r : ℝ) * (lamOf Δ + 2 * S)) : ℝ) : ℂ)) := by
  have hlam : 0 < lamOf Δ := lamOf_pos hΔ
  obtain ⟨S, hS, hW15⟩ := PottsDiscontinuity.fourierRatioExponent (lam := lamOf Δ) (r := (r : ℝ)) hlam
  have hparam : -Real.cosh (lamOf Δ) = Δ := by rw [cosh_lamOf hΔ]; ring
  have hIntegral : (∫ x in (-Real.pi)..Real.pi, ratioEllPrime c x * tauCont Δ x) =
      (∫ x in (-Real.pi)..Real.pi, PottsDiscontinuity.fourierEllPrime (lamOf Δ) x * tau (-Real.cosh (lamOf Δ)) x) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (Measure.ae_ne volume Real.pi),
      ae_restrict_of_ae (Measure.ae_ne volume (-Real.pi))] with x hx hxp _
    have hxIoc : x ∈ Ioc (-Real.pi) Real.pi := by simpa [uIoc_of_le (neg_le_self Real.pi_nonneg)] using hx
    have hxIoo : x ∈ Ioo (-Real.pi) Real.pi := ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxp⟩
    have hc2 : c ^ 2 = 2 + 2 * Real.cosh (lamOf Δ) := by unfold anisotropy at hcΔ; nlinarith [cosh_lamOf hΔ]
    have hEP : ratioEllPrime c x = PottsDiscontinuity.fourierEllPrime (lamOf Δ) x := by
      by_cases hx0 : x = 0
      · subst x; simp [ratioEllPrime, ratioNumerator, PottsDiscontinuity.fourierEllPrime]
      have hfun : ratioEll c =ᶠ[𝓝 x] PottsDiscontinuity.fourierEll (lamOf Δ) := by
        filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2, eventually_ne_nhds hx0] with y hy hy0
        simpa [ratioEll, BetheAnsatz.z] using (PottsDiscontinuity.fourierEll_eq_log_norm hlam hc2 hy hy0).symm
      rw [← ((ratio_hasDerivAt_ell hc hxIoo hx0).congr_of_eventuallyEq hfun.symm).deriv,
        (PottsDiscontinuity.fourierEll_hasDerivAt hlam hxIoo hx0).deriv]
    rw [hEP, hparam, tau_eq_tauCont hΔ hxIoo]
  have hExponent : -(r : ℝ) * Real.log |Δ| + (r : ℝ) * ∫ x in (-Real.pi)..Real.pi, ratioEllPrime c x * tauCont Δ x =
      -(r : ℝ) * (lamOf Δ + 2 * S) := by
    simpa only [show Real.log |Δ| = Real.log |-(Real.cosh (lamOf Δ))| by rw [hparam], hIntegral] using hW15
  refine ⟨S, hS, ?_⟩
  rw [← hExponent]
  have hnormP : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2) (p i) (hp i)
      (half_pos_of_half_sub_pos N r hn i) (two_mul_half_le N i) x - rho Δ x) (hbp i)) atTop (𝓝 0) :=
    ratio_densityNorm_tendsto_of_rate hΔ N hNlim _ hbp (hrate.mono fun _ h => h.1)
  have hBulkExp := (Real.continuous_exp.tendsto _).comp
    (ratio_bulk_log_limit hΔ r N h4 hr hN hn p q hp hq hpBE hqBE hNlim hbp hbq hK hrate hc)
  have habs : 0 < |Δ| := abs_pos.2 (by linarith)
  by_cases heven : r % 2 = 0
  · simp only [heven, ↓reduceIte]
    let s := r / 2
    have hcount (i : ℕ) : s + (N i / 2 - r) + s = N i / 2 := by dsimp [s]; have := hr i; omega
    have hB : Tendsto (fun i => ((∏ j : Fin s, ‖M c (z (p i ⟨j.val, by have := hcount i; omega⟩))‖) ^ 2)⁻¹) atTop
        (𝓝 (Real.exp (-(r : ℝ) * Real.log |Δ|))) := by
      have ht := tendsto_finsetProd (univ : Finset (Fin s)) fun j _ =>
        ratio_modulus_tendsto_endpoint (ratio_tendsto_root_left hΔ N h4 hN p hp hNlim hbp hnormP
          (fun i => ⟨j.val, by have := hcount i; omega⟩) s (fun _ => by change j.val ≤ s; omega)) c
      simp only [prod_const, card_univ, Fintype.card_fin] at ht
      have hpow : Real.exp ((r : ℝ) * Real.log |Δ|) = |Δ| ^ r := by rw [Real.exp_nat_mul, Real.exp_log habs]
      have hval : ((|anisotropy c| ^ s) ^ 2)⁻¹ = Real.exp (-(r : ℝ) * Real.log |Δ|) := by
        rw [hcΔ, ← pow_mul, show s * 2 = r by dsimp [s]; omega, ← hpow, ← Real.exp_neg]; congr 1; ring
      rw [← hval]; exact (ht.pow 2).inv₀ (pow_ne_zero 2 (pow_ne_zero s (abs_ne_zero.2 (by linarith [anisotropy_lt_neg_one hc]))))
    have hreal := hBulkExp.mul hB
    rw [← Real.exp_add, show (r : ℝ) * (∫ x in (-Real.pi)..Real.pi, ratioEllPrime c x * tauCont Δ x) + -(r : ℝ) * Real.log |Δ| =
        -(r : ℝ) * Real.log |Δ| + (r : ℝ) * ∫ x in (-Real.pi)..Real.pi, ratioEllPrime c x * tauCont Δ x by ring] at hreal
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun i => ?_
    dsimp only [Function.comp_def]
    rw [ratio_even_quotient_split (hcount i) hc (hp i) (hq i)]
    congr 2; rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.exp_sub, ratio_exp_ell hc, ratio_exp_ell hc]; simp only [alignedRoot, heven, ↓reduceIte, s]
  · simp only [heven, ↓reduceIte]
    obtain ⟨s, hrs⟩ : ∃ s : ℕ, r = 2 * s + 1 := ⟨r / 2, by omega⟩
    subst r
    have hcountN (i : ℕ) : N i = 2 * ((N i / 2 - (2 * s + 1)) + (2 * s + 1)) := by obtain ⟨m, hm⟩ := h4 i; have := hr i; omega
    have hnormQ : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (N i / 2 - (2 * s + 1)) (q i) (hq i)
        (hn i) (two_mul_half_sub_le N (2 * s + 1) i) x - rho Δ x) (hbq i)) atTop (𝓝 0) :=
      ratio_densityNorm_tendsto_of_rate hΔ N hNlim _ hbq (hrate.mono fun _ h => h.2)
    let l : ∀ i, Fin (N i / 2 - (2 * s + 1)) := fun i => ⟨(N i / 2 - (2 * s + 1)) / 2, Nat.div_lt_self (hn i) Nat.one_lt_two⟩
    have hzero (i : ℕ) : q i (l i) = 0 := by
      have hrev : Fin.rev (l i) = l i := Fin.ext (by simp only [Fin.val_rev, l]; obtain ⟨m, hm⟩ := h4 i; have := hr i; omega)
      have h := (hq i).2.2 (l i); rw [hrev] at h; linarith
    have hA : Tendsto (fun i => ratioZeroCoefficient (anisotropy c) c (N i) (q i) (l i) / (2 * (N i : ℝ))) atTop
        (𝓝 (c ^ 2 * Real.pi * rho Δ 0)) := by
      simpa only [hcΔ] using ratio_odd_A_tendsto hΔ c (2 * s + 1) N (fun i => N i / 2 - (2 * s + 1)) q hq hn
        (fun i => two_mul_half_sub_le N (2 * s + 1) i) hcountN hNlim hbq hnormQ l hzero
    have hfirstBound (i : ℕ) : 0 < N i / 4 := by obtain ⟨m, hm⟩ := h4 i; have := hN i; omega
    let x : ℕ → ℝ := fun i => ratioPositiveRoot (N i) (h4 i) (p i) ⟨0, hfirstBound i⟩
    have hscale := ratio_full_positive_rank_scaling hΔ N h4 hN p hp hNlim hbp hnormP 0 hfirstBound
    have hC := ratio_scaled_inverse_norm_tendsto hc (fun i => (N i : ℝ)) x (fun i => (hp i).1 _)
      (fun i => ratio_positiveRoot_pos (h4 i) (hp i) _)
      ((hscale.div_atTop hNlim).congr fun i => mul_div_cancel_left₀ _ (by exact_mod_cast (hN i).ne')) hscale
    have hB : Tendsto (fun i => (‖M c (z (p i ⟨s, by have := hr i; omega⟩))‖ *
        (∏ j : Fin s, ‖M c (z (p i ⟨j.val, by have := hr i; omega⟩))‖) ^ 2)⁻¹) atTop
        (𝓝 (Real.exp (-((2 * s + 1 : ℕ) : ℝ) * Real.log |Δ|))) := by
      have ht := tendsto_finsetProd (univ : Finset (Fin s)) fun j _ =>
        ratio_modulus_tendsto_endpoint (ratio_tendsto_root_left hΔ N h4 hN p hp hNlim hbp hnormP
          (fun i => ⟨j.val, by have := hr i; omega⟩) s (fun _ => by change j.val ≤ s; omega)) c
      simp only [prod_const, card_univ, Fintype.card_fin] at ht
      have hy := ratio_modulus_tendsto_endpoint (ratio_tendsto_root_left hΔ N h4 hN p hp hNlim hbp hnormP
        (fun i => ⟨s, by have := hr i; omega⟩) s (fun _ => le_rfl)) c
      have hpow : Real.exp (((2 * s + 1 : ℕ) : ℝ) * Real.log |Δ|) = |Δ| ^ (2 * s + 1) := by rw [Real.exp_nat_mul, Real.exp_log habs]
      have hval : (|anisotropy c| * (|anisotropy c| ^ s) ^ 2)⁻¹ = Real.exp (-((2 * s + 1 : ℕ) : ℝ) * Real.log |Δ|) := by
        rw [hcΔ, ← pow_mul, ← pow_succ', show s * 2 + 1 = 2 * s + 1 by omega, ← hpow, ← Real.exp_neg]
        congr 1; ring
      rw [← hval]
      exact (hy.mul (ht.pow 2)).inv₀ (mul_ne_zero (abs_ne_zero.2 (by linarith [anisotropy_lt_neg_one hc]))
        (pow_ne_zero 2 (pow_ne_zero s (abs_ne_zero.2 (by linarith [anisotropy_lt_neg_one hc])))))
    have hW := ratio_source_midpoint_limit hΔ hc s N h4 hN p hp hNlim hbp hnormP
    have hsmall : Tendsto (fun i => ratioZeroCoefficient (anisotropy c) c (N i) (q i) (l i) / (2 * (N i : ℝ)) *
        ((N i : ℝ) * ‖M c (z (x i))‖⁻¹) * Real.exp (∑ j : Fin (N i / 4 - s - 1), ratioMidpointLog c (N i) (h4 i) (p i) s j))
        atTop (𝓝 1) := by
      have h1 := (hA.mul hC).mul hW
      have hval : (c ^ 2 * Real.pi * rho Δ 0) * (((((0 : ℕ) : ℝ) + 1 / 2) / rho Δ 0) / c ^ 2) * (2 / Real.pi) = 1 := by
        field_simp [(rho_pos hΔ 0).ne', (show c ≠ 0 by linarith), Real.pi_ne_zero]; ring
      rwa [hval] at h1
    have hreal := hsmall.mul (hB.mul hBulkExp)
    rw [one_mul, ← Real.exp_add] at hreal
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun i => ?_
    dsimp only [Function.comp_def]
    rw [ratio_odd_quotient_factors hc s (N i) (h4 i) (hr i) (hn i) (p i) (hp i) (q i) (hq i) (l i) (hzero i)]
    congr 1; dsimp [x]; ring

end

end PottsDiscontinuity.Bethe
