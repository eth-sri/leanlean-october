module

public import PottsDiscontinuity.Bethe.RatioBulkBounds
public import PottsDiscontinuity.Bethe.RatioBulkPointwise

/-! # Dominated convergence for the singular logarithmic root sum

This module assembles the general analytic moving-test argument. Source
root families are specialized separately: their displacement limit is
Theorem 2.9 and their finite bounds come from the density-rate geometry.
-/

@[expose] public section

open Set Filter MeasureTheory Finset
open scoped Topology BigOperators

namespace PottsDiscontinuity.Bethe

theorem ratio_logsum_tendsto_of_geometry {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {c C M : ℝ} (hc : 2 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (N k : ι → ℕ) (hN : ∀ i, 0 < N i)
    (q a : ∀ i, Fin (k i + 1) → ℝ) (hq : ∀ i, q i ∈ S_n (k i + 1))
    (ha : ∀ i j, a i j ∈ Ioo (-Real.pi) Real.pi) (hs : ∀ i, 2 * (k i + 1) ≤ N i)
    (hNlim : Tendsto (fun i => (N i : ℝ)) l atTop)
    (d : ι → ℝ) (hd : Tendsto d l (𝓝 0)) (hdnonneg : ∀ i, 0 ≤ d i)
    (hmesh : ∀ᶠ i in l, ∀ j : Fin (k i + 1 + 1),
      rootPartitionPoint (k i + 1) (q i) (by omega) j.succ -
        rootPartitionPoint (k i + 1) (q i) (by omega) j.castSucc ≤ d i)
    (hshift : ∀ᶠ i in l, ∀ j, |(N i) * (q i j - a i j)| ≤ C * |q i j|)
    (hupper : ∀ᶠ i in l, ∀ x ∈ Icc (-Real.pi) Real.pi,
      rootStepDensity (N i) (k i + 1) (q i) (hq i) (by omega) (hs i) x ≤ M)
    (w E : ℝ → ℝ)
    (hρ : ∀ x ∈ Ioo (-Real.pi) Real.pi,
      Tendsto (fun i => rootStepDensity (N i) (k i + 1) (q i) (hq i) (by omega) (hs i) x) l (𝓝 (w x)))
    (he : ∀ x ∈ Ioo (-Real.pi) Real.pi, x ≠ 0 →
      Tendsto (fun i => (N i) *
        (q i (ratioRootIndex (by omega) (q i) x) - a i (ratioRootIndex (by omega) (q i) x)))
        l (𝓝 (E x))) :
    Tendsto (fun i => ∑ j, (ratioEll c (q i j) - ratioEll c (a i j))) l
      (𝓝 (∫ x in Icc (-Real.pi) Real.pi, ratioEllPrime c x * E x * w x)) := by
  let B := Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 + Real.pi ^ 2 / 4
  let L := 2 * B * C
  let F : ι → ℝ → ℝ := fun i => ratioInteriorTest (N i) _ (hq i)
    fun j => (N i) * (ratioEll c (q i j) - ratioEll c (a i j))
  let g : ℝ → ℝ := (Icc (-Real.pi) Real.pi).indicator
    fun x => ratioEllPrime c x * E x * w x
  let bound : ℝ → ℝ := (Icc (-Real.pi) Real.pi).indicator fun _ => L * M
  have hpoint : ∀ᵐ x, Tendsto (fun i => F i x) l (𝓝 (g x)) := by
    filter_upwards [volume.ae_ne _, volume.ae_ne Real.pi,
      volume.ae_ne (-Real.pi)] with x hx0 hxp hxm
    by_cases hx : x ∈ Icc (-Real.pi) Real.pi
    · have hxoo : x ∈ Ioo (-Real.pi) Real.pi :=
        by grind
      have ht := ratio_log_step_tendsto hc N k hN q a hq hs hNlim d hd hdnonneg hmesh w E
        hxoo hx0 (hρ x hxoo) (by grind)
      grind [indicator_of_mem]
    grind [ratio_interiorTest_support, indicator_of_notMem, tendsto_const_nhds]
  have hInt := tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall fun i =>
      (ratio_interiorTest_integrable (hq i) _).aestronglyMeasurable) (by
      filter_upwards [hshift, hupper, hNlim.eventually (eventually_ge_atTop _)]
        with i hi hu hiN
      apply Eventually.of_forall
      intro x
      exact ratio_log_step_bound hc (hN i) hC hM hiN (hq i) (ha i) (hs i) hi hu x) (by
      apply (integrable_indicator_iff measurableSet_Icc).mpr
      exact integrableOn_const (by simp)) hpoint
  rw [(integral_indicator measurableSet_Icc)] at hInt
  have hlast : Tendsto
      (fun i => ratioEll c (q i (Fin.last _)) - ratioEll c (a i (Fin.last _))) l (𝓝 0) := by
    have hLlim : Tendsto (fun i => L / (N i)) l _ :=
      tendsto_const_nhds.div_atTop hNlim
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hshift, hNlim.eventually (eventually_ge_atTop _),
      hLlim.eventually (gt_mem_nhds hε)] with i hi hiN hLi
    have hb := ratio_scaled_root_log_bound hc (hN i) hC hiN ((hq i).1 _) (by grind)
      (hi (Fin.last _))
    have hNp : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
    rw [abs_mul, abs_of_pos hNp] at hb
    change (N i) * |ratioEll c _ - ratioEll c _| ≤ L at hb
    have hb' : |ratioEll c (q i (Fin.last _)) - ratioEll c (a i (Fin.last _))| ≤ L / N i := by
      apply (le_div_iff₀ hNp).mpr
      linarith
    grind [Real.dist_eq]
  have hi (i : ι) : (∫ x, F i x) =
      ∑ j : Fin _, (ratioEll c (q i j.castSucc) - ratioEll c (a i j.castSucc)) := by
    rw [ratio_integral_interiorTest (hN i) (hq i), Finset.sum_div] 
    apply Finset.sum_congr rfl
    intro j hj
    have hn : (N i) ≠ 0 := by grind
    field_simp
  have ht := hInt.add hlast
  grind [Fin.sum_univ_castSucc]

end PottsDiscontinuity.Bethe
