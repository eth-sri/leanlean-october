module

public import PottsDiscontinuity.Bethe.AsymptoticInterpolation

/-! # Arzelà--Ascoli applied to continuous offset envelopes -/

@[expose] public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace PottsDiscontinuity.Bethe

theorem exists_uniformly_convergent_subseq_of_lipschitz
    (F : ℕ → ℝ → ℝ) (K : NNReal) (hLip : ∀ i, LipschitzWith K (F i))
    (B : ℝ) (hBound : ∀ i, ∀ x ∈ Icc (-Real.pi) Real.pi, |F i x| ≤ B) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun i x => F (φ i) x) f atTop (Icc (-Real.pi) Real.pi) := by
  let X := Icc (-Real.pi) Real.pi
  let G : ℕ → X →ᵇ ℝ := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => F i x, (hLip i).continuous.comp continuous_subtype_val⟩
  let A : Set _ := range G
  have hALip (g : A) : LipschitzWith K fun x  => g.val x := by
    obtain ⟨i, hi⟩ := g.property
    rw [← hi]
    change LipschitzWith K fun x : X => F i x
    simpa  [mul_one, Function.comp_def] using (hLip i).comp (LipschitzWith.subtype_val X)
  obtain ⟨f, _, φ, hφ, ht⟩ := (BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc A
        (fun g x hg => by
          obtain ⟨i, rfl⟩ := hg
          exact abs_le.mp (hBound i x x.property)) (LipschitzWith.uniformEquicontinuous _ K hALip).equicontinuous).tendsto_subseq fun i => subset_closure ⟨i, rfl⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨IccExtend hpi _, continuous_IccExtend_iff.mpr f.continuous, φ, hφ, ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht) ε hε] with i hi x hx
  rw [IccExtend_of_mem hpi _ hx]
  exact hi ⟨x, hx⟩

theorem rootOffsetExtension_bound {n : ℕ} (hn : 0 < n) (q u : Fin n → ℝ)
    (K : NNReal) {B x : ℝ} (hq : ∀ j, q j ∈ Icc (-Real.pi) Real.pi)
    (hu : ∀ j, |u j| ≤ B) (hx : x ∈ Icc (-Real.pi) Real.pi) :
    |rootOffsetExtension hn q u K x| ≤ B + K * (2 * Real.pi) := by
  apply abs_le.mpr
  constructor
  · apply Finset.le_inf'
    intro j _
    have := (abs_le.mp (hu j)).1
    have := mul_nonneg K.coe_nonneg (abs_nonneg (x - q j))
    have := mul_nonneg K.coe_nonneg (show 0 ≤ 2 * Real.pi by positivity)
    linarith
  let j : Fin n := ⟨0, hn⟩
  have he : rootOffsetExtension hn q u K x ≤ u j + K * |x - q j| :=
    Finset.inf'_le _ (Finset.mem_univ j)
  have hd : |x - q j| ≤ 2 * Real.pi := by grind
  have := mul_le_mul_of_nonneg_left hd K.coe_nonneg
  grind

/-- A genuine compactness statement for the discontinuous source offsets:
apply Arzelà--Ascoli to the canonical continuous envelopes, then transfer
uniform convergence using the vanishing mesh. -/
theorem exists_offset_subseq_of_geometry (r : ℕ) (N : ℕ → ℕ)
    (h4 : ∀ i, 4 ∣ N i) (hr : ∀ i, r ≤ N i / 2) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hq : ∀ i, q i ∈ S_n (N i / 2 - r)) (K : NNReal) (B : ℝ)
    (hbound : ∀ i j, |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) j| ≤ B)
    (hpair : ∀ i j k,
      |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) j -
        offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) k| ≤ K * |q i j - q i k|)
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hmesh : ∀ i, ∀ j : Fin (N i / 2 - r + 1),
      rootPartitionPoint (N i / 2 - r) (q i) (hn i) j.succ -
        rootPartitionPoint (N i / 2 - r) (q i) (hn i) j.castSucc ≤ d i) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun i x => offsetFunction (N (φ i)) r (h4 (φ i)) (hr (φ i))
        (p (φ i)) (q (φ i)) (hn (φ i)) x) f atTop (Icc (-Real.pi) Real.pi) := by
  let G : ℕ → ℝ → ℝ := fun i => rootOffsetExtension (hn i) (q i)
    (offsetDisplacement _ r (h4 i) (hr i) (p i) (q i)) K
  have hGLip (i : ℕ) : LipschitzWith K (G i) := rootOffsetExtension_lipschitz _ _ _ _
  obtain ⟨f, hf, φ, hφ, hlim⟩ := exists_uniformly_convergent_subseq_of_lipschitz G K hGLip _ (by
      intro i x hx
      exact rootOffsetExtension_bound (hn i) _ _ K
        (fun j => ⟨((hq i).1 j).1.le, ((hq i).1 j).2.le⟩) (hbound i) hx)
  refine ⟨f, hf, φ, hφ, ?_⟩
  have hE : Tendsto (fun i => K * d (φ i)) atTop (𝓝 0) := by
    simpa  using (hd.comp hφ.tendsto_atTop).const_mul _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε / 2) (by positivity),
    hE.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with i hi hEi x hx
  have hclose := offsetFunction_sub_extension_le (h4 _) (hr _) (hn _)
    (hq _) K (hpair _) (hmesh (φ i)) hx
  grind [Real.dist_eq]

end PottsDiscontinuity.Bethe
