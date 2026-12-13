/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.WhiteNoise.HaarBasis.DyadicAlgebra

/-! # GaussianFields Haar basis completeness -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology symmDiff

namespace GaussianFields

/-- The explicit inhomogeneous Haar system as a Hilbert basis of `L²(R^d)`. -/
@[expose]
noncomputable def haarHilbertBasis (d : Nat) :
    HilbertBasis (HaarBasisIndex d) ℝ (Lp ℝ 2 (volume : Measure (Vec d))) :=
  HilbertBasis.mk (orthonormal_haarBasisLp d) (by
    classical
    change ⊤ ≤ (haarBasisSubmodule d).topologicalClosure
    let cellWin (n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)
    let boxWin (n : ℕ) : Set (Vec d) := dyadicBoxFinsetUnion (d := d) 0 (cellWin n)
    let winAt (m N : ℕ) : Finset (Fin d → ℤ) := (cellWin m).biUnion (dyadicDescendantCellFinset N)
    have hwinAt (m N : ℕ) : boxWin m = dyadicBoxFinsetUnion (d := d) (N : ℤ) (winAt m N) := by
      simpa [boxWin, winAt] using dyadicBoxFinsetUnion_refine_nat (d := d) (n := 0) (N := N) (Nat.zero_le N) (cellWin m)
    have hwinMono : Monotone boxWin := fun m n hmn x hx => by
      rcases Set.mem_iUnion.1 hx with ⟨c, hc⟩; rcases Set.mem_iUnion.1 hc with ⟨hm, hxc⟩
      refine Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨?_, hxc⟩⟩
      simp only [cellWin, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
      intro r; have hZ : (m : ℤ) ≤ n := by exact_mod_cast hmn
      exact ⟨le_trans (neg_le_neg hZ) (hm r).1, le_trans (hm r).2 hZ⟩
    have huniv : (⋃ n : ℕ, boxWin n) = Set.univ := Set.eq_univ_iff_forall.2 fun x => by
      let c : Fin d → ℤ := fun r => ⌊x r⌋
      let n : ℕ := ∑ r : Fin d, Int.natAbs (c r)
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨?_, fun r _ => by
        simpa [c, dyadicPower] using mem_dyadicInterval_floor 0 (x r)⟩⟩⟩
      simp only [cellWin, Fintype.mem_piFinset, Finset.mem_Icc]
      intro r
      have hle : ((Int.natAbs (c r) : ℕ) : ℤ) ≤ n := by
        exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (Int.natAbs (c i))) (Finset.mem_univ r)
      exact abs_le.1 (by simpa [Int.natCast_natAbs] using hle)
    have hspan : (volume : Measure (Vec d)).FiniteSpanningSetsIn (nonnegativeDyadicBoxAlgebra d) := {
      set := boxWin
      set_mem := fun n => (isSetAlgebra_nonnegativeDyadicBoxAlgebra d).biUnion_mem (cellWin n)
        fun c _ => nonnegativeDyadicBoxFamily_subset_algebra d ⟨(0, c), rfl⟩
      finite := fun n => measure_biUnion_lt_top (Finset.finite_toSet _) fun c _ => lt_top_iff_ne_top.2 (volume_dyadicBox_ne_top 0 c)
      spanning := huniv }
    have hdAlg : (volume : Measure (Vec d)).MeasureDense (nonnegativeDyadicBoxAlgebra d) :=
      Measure.MeasureDense.of_generateFrom_isSetAlgebra_sigmaFinite
        (isSetAlgebra_nonnegativeDyadicBoxAlgebra d) hspan
        (measurableSpace_eq_generateFrom_nonnegativeDyadicBoxAlgebra d)
    have hinter {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxAlgebra d) (m : ℕ) :
        s ∩ boxWin m ∈ nonnegativeDyadicBoxFinsetUnionFamily d := by
      suffices ∃ n : ℕ, ∃ cells : Finset (Fin d → ℤ), s ∩ boxWin m = dyadicBoxFinsetUnion (d := d) (n : ℤ) cells by
        rcases this with ⟨n, cells, h⟩; exact ⟨(n, cells), h.symm⟩
      unfold nonnegativeDyadicBoxAlgebra at hs
      induction hs using generateSetAlgebra_induction with
      | base t ht =>
        rcases ht with ⟨p, rfl⟩
        exact ⟨p.1, {p.2} ∩ winAt m p.1, by rw [dyadicBoxFinsetUnion_inter, dyadicBoxFinsetUnion_singleton, hwinAt]⟩
      | empty => exact ⟨0, ∅, by simp [dyadicBoxFinsetUnion_empty]⟩
      | compl t _ ih =>
        rcases ih with ⟨n, cells, hc⟩
        refine ⟨n, winAt m n \ cells, ?_⟩
        rw [show tᶜ ∩ boxWin m = boxWin m \ (t ∩ boxWin m) by ext x; by_cases hx : x ∈ t <;> by_cases hw : x ∈ boxWin m <;> simp [hx, hw],
          hc, hwinAt, dyadicBoxFinsetUnion_diff]
      | union t u _ _ iht ihu =>
        rcases iht with ⟨nt, ct, hct⟩; rcases ihu with ⟨nu, cu, hcu⟩
        let N := max nt nu
        refine ⟨N, ct.biUnion (dyadicDescendantCellFinset (N - nt)) ∪ cu.biUnion (dyadicDescendantCellFinset (N - nu)), ?_⟩
        rw [Set.union_inter_distrib_right, hct, hcu,
          dyadicBoxFinsetUnion_refine_nat (d := d) (Nat.le_max_left nt nu) ct,
          dyadicBoxFinsetUnion_refine_nat (d := d) (Nat.le_max_right nt nu) cu, dyadicBoxFinsetUnion_union]
    have hdFin : (volume : Measure (Vec d)).MeasureDense (nonnegativeDyadicBoxFinsetUnionFamily d) := {
      measurable := fun _ hs => measurableSet_of_mem_nonnegativeDyadicBoxFinsetUnionFamily hs
      approx := fun s hs hμs ε hε => by
        obtain ⟨t, ht_alg, hμt, hst⟩ := hdAlg.fin_meas_approx hs hμs (ε / 2) (by linarith)
        have htail : Tendsto (fun n : ℕ => (volume : Measure (Vec d)) (t \ boxWin n)) atTop (𝓝 0) := by
          have h := tendsto_measure_iInter_atTop (μ := (volume : Measure (Vec d)))
            (fun n => ((hdAlg.measurable t ht_alg).diff (measurableSet_dyadicBoxFinsetUnion (d := d) 0 (cellWin n))).nullMeasurableSet)
            (fun m n hmn x hx => ⟨hx.1, fun hw => hx.2 (hwinMono hmn hw)⟩)
            ⟨0, ne_top_of_le_ne_top hμt (measure_mono Set.sdiff_subset)⟩
          have hempty : (⋂ n : ℕ, t \ boxWin n) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
            have : x ∈ ⋃ n, boxWin n := by rw [huniv]; trivial
            rcases Set.mem_iUnion.1 this with ⟨n, hn⟩; exact (Set.mem_iInter.1 hx n).2 hn
          change Tendsto (fun n : ℕ => (volume : Measure (Vec d)) (t \ boxWin n)) atTop (𝓝 ((volume : Measure (Vec d)) (⋂ n, t \ boxWin n))) at h
          rwa [hempty, measure_empty] at h
        obtain ⟨N, hN⟩ := eventually_atTop.1 (htail.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 (by linarith : 0 < ε / 2))))
        refine ⟨t ∩ boxWin N, hinter ht_alg N, ?_⟩
        have htu : t ∆ (t ∩ boxWin N) = t \ boxWin N := by grind
        calc (volume : Measure (Vec d)) (s ∆ (t ∩ boxWin N))
            ≤ (volume : Measure (Vec d)) (s ∆ t) + (volume : Measure (Vec d)) (t ∆ (t ∩ boxWin N)) := measure_symmDiff_le _ _ _
          _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hst (by simpa [htu] using hN N le_rfl)
          _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring }
    let M := (haarBasisSubmodule d).topologicalClosure
    have hall : ∀ f : Lp ℝ 2 (volume : Measure (Vec d)), f ∈ M :=
      Lp.induction (E := ℝ) (μ := (volume : Measure (Vec d))) (p := (2 : ℝ≥0∞)) (motive := fun f => f ∈ M)
        (by norm_num)
        (fun c s hs hμs_lt => by
          have hμs : (volume : Measure (Vec d)) s ≠ ∞ := ne_of_lt hμs_lt
          have hsmul : c • indicatorConstLp 2 hs hμs (1 : ℝ) = indicatorConstLp 2 hs hμs c := Lp.ext <| by
            filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hs hμs (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (Vec d))) (hs := hs) (hμs := hμs) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (Vec d))) (hs := hs) (hμs := hμs) (c := c)] with x h1 h2 h3
            rw [h1]; change c * _ = _; rw [h2, h3]; by_cases hx : x ∈ s <;> simp [hx]
          rw [Lp.simpleFunc.coe_indicatorConst, ← hsmul]
          refine M.smul_mem c (closure_minimal (s := {indicatorConstLp 2 (hdFin.measurable t ht) hμt (1 : ℝ) |
              (t : Set (Vec d)) (ht : t ∈ nonnegativeDyadicBoxFinsetUnionFamily d) (hμt : (volume : Measure (Vec d)) t ≠ ∞)}) ?_
            (haarBasisSubmodule d).isClosed_topologicalClosure
            (hdFin.indicatorConstLp_subset_closure (p := 2) (c := (1 : ℝ)) ⟨s, hs, hμs, rfl⟩))
          rintro _ ⟨t, ht, hμt, rfl⟩
          exact (haarBasisSubmodule d).le_topologicalClosure
            (indicatorConstLp_mem_haarBasisSubmodule_of_mem_nonnegativeDyadicBoxFinsetUnionFamily ht (hdFin.measurable t ht) hμt))
        (fun _ _ _ _ _ hf hg => M.add_mem hf hg) (haarBasisSubmodule d).isClosed_topologicalClosure
    exact fun f _ => hall f)

theorem coe_haarHilbertBasis (d : Nat) :
    ⇑(haarHilbertBasis d) =
      (haarBasisLp : HaarBasisIndex d → Lp ℝ 2 (volume : Measure (Vec d))) :=
  HilbertBasis.coe_mk _ _

end GaussianFields
