/-
Copyright (c) 2025-2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import DOZZ.GFFStructure.MetricChaining
public import Mathlib.Topology.MetricSpace.CoveringExponent
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.MetricSeparated
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

open MeasureTheory _root_.Metric _root_.EMetric _root_.Set
open scoped ENNReal NNReal Pointwise

namespace DOZZ.Proofs

abbrev HasBoundedCoveringNumber {T : Type*} [PseudoEMetricSpace T]
    (A : Set T) (c : ℝ≥0∞) (d : ℝ) : Prop := _root_.Metric.HasCoveringExponent A c d

lemma TotallyBounded.coveringNumber_ne_top {E : Type*} [PseudoEMetricSpace E] {A : Set E}
    (hA : TotallyBounded A) {r : ℝ≥0} (hr : r ≠ 0) : coveringNumber r A ≠ ⊤ := by
  obtain ⟨C, hCs, hCf, hCc⟩ := exists_finite_isCover_of_totallyBounded hr hA
  exact ne_top_of_le_ne_top (by simpa) (IsCover.coveringNumber_le_encard hCs hCc)

lemma HasBoundedCoveringNumber.ediam_le {T : Type*} [PseudoEMetricSpace T] {A : Set T}
    {c : ℝ≥0∞} {d : ℝ} (h : HasBoundedCoveringNumber A c d) (hd : 0 < d) :
    Metric.ediam A ≤ c ^ d⁻¹ := by
  rcases eq_or_ne (Metric.ediam A) 0 with h0 | h0
  · simp [h0]
  have hA : A.Nonempty := Set.nonempty_iff_ne_empty.2 fun hE => h0 (by simp [hE])
  have hε : ((Metric.ediam A).toNNReal : ℝ≥0∞) = Metric.ediam A := ENNReal.coe_toNNReal h.ediam_lt_top.ne
  have h1 : 1 ≤ c * (Metric.ediam A)⁻¹ ^ d :=
    le_trans (by exact_mod_cast Order.one_le_iff_pos.mpr (coveringNumber_pos_iff.mpr hA))
      (hε ▸ h.coveringNumber_le (Metric.ediam A).toNNReal hε.le)
  have h2 : Metric.ediam A ^ d ≤ c := by
    have := mul_le_mul' h1 (le_refl (Metric.ediam A ^ d))
    rwa [one_mul, mul_assoc, ← ENNReal.mul_rpow_of_ne_top (by simp [h0]) h.ediam_lt_top.ne,
      ENNReal.inv_mul_cancel h0 h.ediam_lt_top.ne, ENNReal.one_rpow, mul_one] at this
  calc Metric.ediam A = (Metric.ediam A ^ d) ^ d⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hd.ne', ENNReal.rpow_one]
    _ ≤ c ^ d⁻¹ := ENNReal.rpow_le_rpow h2 (by positivity)

structure IsCoverWithBoundedCoveringNumber {T : Type*} [PseudoEMetricSpace T]
    (C : ℕ → Set T) (A : Set T) (c : ℕ → ℝ≥0∞) (d : ℕ → ℝ) where
  c_ne_top : ∀ n, c n ≠ ∞
  d_pos : ∀ n, 0 < d n
  isOpen : ∀ n, IsOpen (C n)
  totallyBounded : ∀ n, TotallyBounded (C n)
  hasBoundedCoveringNumber : ∀ n, HasBoundedCoveringNumber (C n) (c n) (d n)
  mono : ∀ n m, n ≤ m → C n ⊆ C m
  subset_iUnion : A ⊆ ⋃ i, C i

theorem hasCoveringExponent_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (x : E) (r : ℝ≥0) (hr : 0 < r) :
    Metric.HasCoveringExponent (Metric.closedEBall x r)
      ((4 * r : ℝ≥0∞) ^ (Module.finrank ℝ E)) (Module.finrank ℝ E) := by
  have hdim : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  refine ⟨lt_of_le_of_lt Metric.ediam_closedEBall_le (by finiteness), fun ε hε => ?_⟩
  obtain rfl | hεpos := eq_zero_or_pos ε
  · simp [hdim, hr.ne']
  have hε2 : (ε : ℝ≥0∞) / 2 = ↑(ε / 2) := by simp
  have hvol_pos : volume (Metric.closedEBall (0 : E) (ε / 2)) ≠ 0 :=
    (Metric.measure_closedEBall_pos volume _ (ENNReal.div_ne_zero.2 ⟨mod_cast hεpos.ne', by norm_num⟩)).ne'
  have hvol_top : volume (Metric.closedEBall (0 : E) (ε / 2)) ≠ ⊤ := by
    rw [hε2, Metric.closedEBall_coe]; exact (ProperSpace.isCompact_closedBall _ _).measure_ne_top
  have hsep_vol : ∀ {C : Set E}, C.Countable → IsSeparated (ε : ℝ≥0∞) C →
      C ⊆ Metric.closedEBall x r →
      (C.encard : ℝ≥0∞) * volume (Metric.closedEBall (0 : E) (ε / 2)) ≤
        volume (Metric.closedEBall x (r + ε / 2)) := fun {C} hCc hCs hCsub => by
    have hdisj : C.PairwiseDisjoint (Metric.closedEBall · ((ε : ℝ≥0∞) / 2)) := fun a ha b hb hab => by
      by_contra hnd
      obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 hnd
      exact lt_irrefl (edist a b) <| calc
        edist a b ≤ edist a z + edist b z := edist_triangle_right a b z
        _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add (Metric.mem_closedEBall'.1 hz1) (Metric.mem_closedEBall'.1 hz2)
        _ < edist a b := by rw [ENNReal.add_halves]; exact hCs ha hb hab
    calc (C.encard : ℝ≥0∞) * volume (Metric.closedEBall (0 : E) (ε / 2))
        = ∑' y : C, volume (Metric.closedEBall (y : E) (ε / 2)) := by
            simp_rw [hε2, Metric.closedEBall_coe, Measure.addHaar_closedBall_center volume, ENNReal.tsum_const]; simp
      _ = volume (⋃ y ∈ C, Metric.closedEBall y (ε / 2)) :=
            (measure_biUnion hCc hdisj fun _ _ => Metric.isClosed_closedEBall.measurableSet).symm
      _ ≤ volume (Metric.closedEBall x (r + ε / 2)) := measure_mono fun z hz => by
            obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.1 hz
            exact (edist_triangle z y x).trans ((add_le_add (Metric.mem_closedEBall.1 hz) (Metric.mem_closedEBall.1 (hCsub hy))).trans_eq (add_comm _ _))
  have hpack_lt : packingNumber ε (Metric.closedEBall x r) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hlt_top : volume (Metric.closedEBall x (r + ε / 2)) < ⊤ := by
      rw [show (r : ℝ≥0∞) + (ε : ℝ≥0∞) / 2 = ↑(r + ε / 2) by simp, Metric.closedEBall_coe]
      exact (ProperSpace.isCompact_closedBall _ _).measure_lt_top
    have hsup : ⨆ C : Set E, ⨆ (_ : C ⊆ Metric.closedEBall x r), ⨆ (_ : IsSeparated (ε : ℝ≥0∞) C),
        (C.encard : ℝ≥0∞) * volume (Metric.closedEBall (0 : E) (ε / 2)) = ⊤ := by
      simp_rw [← ENNReal.iSup_mul, ← ENat.toENNReal_iSup]; rw [← packingNumber, htop, ENat.toENNReal_top, ENNReal.top_mul hvol_pos]
    have hle : ⨆ C : Set E, ⨆ (_ : C ⊆ Metric.closedEBall x r), ⨆ (_ : IsSeparated (ε : ℝ≥0∞) C),
        (C.encard : ℝ≥0∞) * volume (Metric.closedEBall (0 : E) (ε / 2)) ≤ volume (Metric.closedEBall x (r + ε / 2)) :=
      iSup_le fun C => iSup₂_le fun hsub hsep => by
        by_cases hfin : C.encard = ⊤
        · have hinf : C.Infinite := Set.encard_eq_top_iff.1 hfin
          let C' := Set.range fun n : ℕ => (hinf.natEmbedding C n : E)
          have hC'sub : C' ⊆ C := by rintro _ ⟨n, rfl⟩; exact (hinf.natEmbedding C n).2
          have hC'card : C'.encard = ⊤ := Set.encard_eq_top_iff.2 (Set.infinite_range_of_injective fun _ _ h =>
            (hinf.natEmbedding C).injective (SetCoe.ext h))
          have hle' := hsep_vol (Set.countable_range _) (hsep.mono hC'sub) (hC'sub.trans hsub)
          rw [hC'card, ENat.toENNReal_top, ENNReal.top_mul hvol_pos] at hle'
          exact le_top.trans hle'
        · exact hsep_vol (Set.Finite.countable (by simpa using hfin)) hsep hsub
    exact hlt_top.not_ge (hsup ▸ hle)
  have hcov : (coveringNumber ε (Metric.closedEBall x r) : ℝ≥0∞) ≤ (2 * r / (ε : ℝ≥0∞) + 1) ^ Module.finrank ℝ E := by
    have h1 : (coveringNumber ε (Metric.closedEBall x r) : ℝ≥0∞) ≤
        volume (Metric.closedEBall x (r + ε / 2)) / volume (Metric.closedEBall (0 : E) (ε / 2)) := by
      grw [coveringNumber_le_packingNumber, ENNReal.le_div_iff_mul_le (Or.inl hvol_pos) (Or.inl hvol_top)]
      rw [← encard_maximalSeparatedSet hpack_lt.ne]
      have hfin : (maximalSeparatedSet ε (Metric.closedEBall x r)).encard ≠ ⊤ := by
        rw [encard_maximalSeparatedSet hpack_lt.ne]; exact hpack_lt.ne
      exact hsep_vol (Set.Finite.countable (by simpa using hfin)) isSeparated_maximalSeparatedSet maximalSeparatedSet_subset
    have h2 : volume (Metric.closedEBall x (r + ε / 2)) / volume (Metric.closedEBall (0 : E) (ε / 2)) =
        ENNReal.ofReal (((r : ℝ) + (ε : ℝ) / 2) / ((ε : ℝ) / 2)) ^ Module.finrank ℝ E := by
      rw [show (r : ℝ≥0∞) + (ε : ℝ≥0∞) / 2 = ↑(r + ε / 2) by simp, hε2,
        Metric.closedEBall_coe, Metric.closedEBall_coe,
        InnerProductSpace.volume_closedBall, InnerProductSpace.volume_closedBall,
        ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]
      simp_rw [← ENNReal.rpow_natCast]
      rw [← ENNReal.div_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
      simp
    refine h1.trans (h2.trans_le (pow_le_pow_left' ?_ _))
    have hEq : ((r : ℝ) + (ε : ℝ) / 2) / ((ε : ℝ) / 2) = 2 * (r : ℝ) / (ε : ℝ) + 1 := by
      have : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hεpos.ne'
      field_simp
    rw [hEq, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hεpos), ENNReal.ofReal_mul (by positivity)]
    simp
  have hrat : (1 : ℝ≥0∞) ≤ 2 * r / ε :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by simp [hεpos.ne'])) (Or.inl (by simp))).2
      (by simpa using hε.trans Metric.ediam_closedEBall_le)
  calc (coveringNumber ε (Metric.closedEBall x r) : ℝ≥0∞)
      ≤ (2 * r / (ε : ℝ≥0∞) + 1) ^ Module.finrank ℝ E := hcov
    _ ≤ (4 * r / (ε : ℝ≥0∞)) ^ Module.finrank ℝ E := pow_le_pow_left'
        ((add_le_add le_rfl hrat).trans_eq (by rw [← ENNReal.add_div, ← add_mul]; norm_num)) _
    _ = _ := by simp only [div_eq_mul_inv, mul_pow, ENNReal.rpow_natCast]

theorem isCoverWithBoundedCoveringNumber_balls (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] :
    IsCoverWithBoundedCoveringNumber (fun n : ℕ => Metric.ball (0 : E) ((n : ℝ) + 1))
      Set.univ (fun n => (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) *
        (4 * ((n : ℝ≥0∞) + 1)) ^ (Module.finrank ℝ E)) (fun _ => (Module.finrank ℝ E : ℝ)) where
  c_ne_top _ := by finiteness
  d_pos _ := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  isOpen _ := Metric.isOpen_ball
  totallyBounded n := (isCompact_closedBall (0 : E) ((n : ℝ) + 1)).totallyBounded.subset Metric.ball_subset_closedBall
  hasBoundedCoveringNumber n := by
    have hcl := hasCoveringExponent_closedBall (0 : E) (n + 1) (by positivity)
    simp only [Metric.closedEBall_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hcl
    simpa only [Metric.closedEBall_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      ENNReal.rpow_natCast, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one] using
      Metric.HasCoveringExponent.subset hcl (Metric.ball_subset_closedBall (x := (0 : E)) (ε := ((n : ℝ) + 1)))
        (Nat.cast_nonneg (Module.finrank ℝ E))
  mono _ _ hnm := Metric.ball_subset_ball (add_le_add_left (Nat.cast_le.mpr hnm) 1)
  subset_iUnion x _ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact Set.mem_iUnion.mpr ⟨n, by simpa only [Metric.mem_ball, dist_zero_right] using hn.trans (lt_add_one _)⟩

end DOZZ.Proofs
