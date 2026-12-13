module

public import PottsDiscontinuity.Duality.Decay
public import PottsDiscontinuity.RCMProof.Contracts
public import PottsDiscontinuity.TorusLoops.Lemma314Corrected

@[expose] public section

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity MeasureTheory

theorem lemma314_square_boundary_decay_of_nonpercolation
    (q : Set.Ici (1 : ℝ)) (μ : Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP
      (FK.criticalParameters q).toQ 0 μ)
    (hno : μ (Duality.infiniteClusterAt (0, 0)) = 0) :
    Filter.Tendsto
      (fun n => (((Classical.choose (FK.freeBoxLimit_existsUnique
        (TorusLoops.rectangleFKParameters q)))
          (Zhang.boundaryConnectionEvent n) : NNReal) : ℝ))
      Filter.atTop (nhds 0) := by
  let θ := TorusLoops.rectangleFKParameters q
  let ν := Classical.choose (FK.freeBoxLimit_existsUnique θ)
  have hν : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 ν.toMeasure :=
    FK.isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν
      ((Classical.choose_spec (FK.freeBoxLimit_existsUnique θ)).1 (fun _ => (0, 0)) (fun n => n)
        FK.origin_latticeBox_nested FK.origin_latticeBox_exhaustive)
  have hμν : μ = ν.toMeasure := PottsDiscontinuity.rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ hν
  have hzero := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
    ((Zhang.tendsto_boundaryConnection_zero_iff ν.toMeasure).2 (by
      rw [← hμν]; simpa [Duality.infiniteClusterAt, Duality.cluster, RCInfinite.infiniteAt, RCInfinite.cluster] using hno))
  have hzero' : Filter.Tendsto (fun n => ν.toMeasure.real (Zhang.boundaryConnectionEvent n)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Measure.real] using hzero
  exact hzero'.congr fun n => ProbabilityMeasure.measureReal_eq_coe_coeFn ν (Zhang.boundaryConnectionEvent n)

theorem windingLoopDensityLogRate_abs_bounded
    (q : Set.Ici (1 : ℝ)) {N : ℕ} (hN : Even N) (hNp : 0 < N)
    (harm : TorusLoops.rectangleFreeOneArmProbability q (N / 2 - 1) ≤
      TorusLoops.windingLoopTailArmThreshold q 1) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n => abs (TorusLoops.windingLoopDensityLogRate hN hNp q n)) := by
  let C₀ := TorusLoops.windingLoopDensityLogOffset q
  let C₁ := TorusLoops.windingLoopDensityLogSlope q
  have hC : 0 ≤ C₀ + C₁ := add_nonneg (TorusLoops.windingLoopDensityLogOffset_nonneg q) (TorusLoops.windingLoopDensityLogSlope_nonneg q)
  refine Filter.isBoundedUnder_of_eventually_le (a := C₁ / 2 + (C₀ + C₁) / 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (9 * N)] with n hn
  have hrate := TorusLoops.abs_windingLoopDensityLogRate_le hN hNp q 1 n (by norm_num) (by omega) (by omega) harm
  have hden : (2 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    linarith
  have hrem := div_le_div_of_nonneg_left hC (by norm_num) hden
  simpa [C₀, C₁] using hrate.trans (by linarith)

theorem lemma314_limsup_and_one_arm_cutoff
    (q : Set.Ici (1 : ℝ))
    (hzero : Filter.Tendsto
      (fun n => (((Classical.choose (FK.freeBoxLimit_existsUnique
        (TorusLoops.rectangleFKParameters q)))
          (Zhang.boundaryConnectionEvent n) : NNReal) : ℝ))
      Filter.atTop (nhds 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : {k : ℕ // 2 ≤ k}, ∀ (N : ℕ) (hN : Even N) (hNlarge : N₀.val ≤ N),
      Filter.limsup (fun n => abs (TorusLoops.windingLoopDensityLogRate hN (by omega) q n)) Filter.atTop ≤ ε ∧
      TorusLoops.rectangleFreeOneArmProbability q (N / 2 - 1) ≤ TorusLoops.windingLoopTailArmThreshold q 1 := by
  obtain ⟨Nlim, hlim⟩ := TorusLoops.lemma_3_14_corrected_limsup q hzero ε hε
  obtain ⟨Narm, harm⟩ := Filter.eventually_atTop.1
    (((TorusLoops.tendsto_rectangleFreeOneArmProbability_of_boundaryConnection_zero q hzero).eventually
      (Iio_mem_nhds (TorusLoops.windingLoopTailArmThreshold_pos q 1))).mono fun _ h => h.le)
  exact ⟨⟨max Nlim.val Narm, le_trans Nlim.property (le_max_left _ _)⟩, fun N hN hNl =>
    ⟨hlim N hN ((le_max_left _ _).trans hNl), harm N ((le_max_right _ _).trans hNl)⟩⟩

end PottsDiscontinuity.RCMProof
