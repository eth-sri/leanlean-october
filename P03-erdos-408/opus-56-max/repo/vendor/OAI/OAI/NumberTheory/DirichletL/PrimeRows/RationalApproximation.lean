module

public import OAI.NumberTheory.DirichletL.Poisson.OscillatoryGaussian

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset ActualEisensteinCubic ShortDraftLatticeCount

open scoped Topology

namespace OscSpecial

variable (a b : ℝ)

noncomputable def phaseBoundConstant  :=
  2 * (|a - b| + |a| + |b|) + 1

theorem phaseBoundConstant_pos :
    0 < phaseBoundConstant a b := by
  unfold phaseBoundConstant
  positivity

theorem quadratic_phase_abs_le (k l) :
    |(a - b) * k ^ 2 + 2 * a * k * l + b * l ^ 2| ≤
      phaseBoundConstant a b * (k ^ 2 + k * l + l ^ 2) := by
  let Q : ℝ := k ^ 2 + k * l + l ^ 2
  have hQ : 0 ≤ Q := by
    nlinarith [sq_nonneg (k + l), sq_nonneg k, sq_nonneg l]
  have hsum : k ^ 2 + l ^ 2 ≤ 2 * Q := by
    nlinarith [sq_nonneg (k + l)]
  have hl : l ^ 2 ≤ 2 * Q := by nlinarith [hsum, sq_nonneg k]
  have htri :
      |(a - b) * k ^ 2 + 2 * a * k * l + b * l ^ 2| ≤
        |a - b| * k ^ 2 + 2 * |a| * |k| * |l| + |b| * l ^ 2 := by
    calc
      |(a - b) * k ^ 2 + 2 * a * k * l + b * l ^ 2| ≤
          |(a - b) * k ^ 2| + |2 * a * k * l| + |b * l ^ 2| := by
        calc
          _ ≤ |(a - b) * k ^ 2 + 2 * a * k * l| + |b * l ^ 2| := abs_add_le _ _
          _ ≤ _ := by
            have hh := abs_add_le ((a - b) * k ^ 2) (2 * a * k * l)
            linarith
      _ = _ := by
        simp
  unfold phaseBoundConstant
  nlinarith [mul_le_mul_of_nonneg_left (show k ^ 2 ≤ 2 * Q by nlinarith [hsum, sq_nonneg l]) (abs_nonneg (a - b)), mul_le_mul_of_nonneg_left ((show 2 * |k| * |l| ≤ k ^ 2 + l ^ 2 by nlinarith [sq_nonneg (|k| - |l|), sq_abs k, sq_abs l]).trans hsum) (abs_nonneg a), mul_le_mul_of_nonneg_left hl (abs_nonneg b)]

end OscSpecial

namespace GaussianMoment

theorem scaled_moment_vanishes_const (K) (hK : 0 < K) :
    Tendsto
      (fun η => η ^ 3 *
        ∑' z : ℤ × ℤ, RankTwoPoisson.eisQ z * realGauss (K * η) z)
      (𝓝[>] 0) (𝓝 0) := by
  have hscale : Tendsto (fun η => K * η)
      (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun η : ℝ => K * η) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_pos hK hη
  have h' := (scaled_moment_vanishes.comp hscale).const_mul (1 / K ^ 3)
  grind

end GaussianMoment

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

private theorem breveE_period_div_lam_O (z : O) :
    ShortDraftTrace.breveE (eisEmbedding z / eisLam) = 1 := by
  let a := (ActualEisensteinCoordinates.coords z).1
  let b := (ActualEisensteinCoordinates.coords z).2
  rw [(ActualEisensteinCoordinates.eval_coords z).symm, eisEmbedding_eval]
  exact ConcreteBreveE.breveE_period_coordinates a b

section
variable (c y : O)

noncomputable def fixedDualPhase  :=
  ShortDraftTrace.breveE (eisEmbedding (-(c*y^2)) / eisLam / 4)

theorem fixedDualPhase_period_two (w) :
    fixedDualPhase c (y + 2*w) = fixedDualPhase c y := by
  let d : O := -(c * (y*w+w^2))
  have hO : -(c * (y + 2*w)^2) = -(c*y^2) + 4*d := by
    ring
  have h4 : eisEmbedding (4*d) = 4 * eisEmbedding d := by
    simp only [map_mul, map_ofNat]
  unfold fixedDualPhase
  rw [show eisEmbedding (-(c * (y + 2*w)^2)) / eisLam / 4 = eisEmbedding (-(c*y^2)) / eisLam / 4 + eisEmbedding d / eisLam by grind, AddChar.map_add_eq_mul, breveE_period_div_lam_O, mul_one]

theorem fixedDualPhase_eq_of_mod_two (z)
    (h : Ideal.Quotient.mk (Ideal.span { 2 }) y =
      Ideal.Quotient.mk (Ideal.span { 2 }) z) :
    fixedDualPhase c y = fixedDualPhase c z := by
  obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton).mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h)
  rw [show y = z + 2*w by grind, fixedDualPhase_period_two]

end

theorem fixedDualPhase_weighted_partition (c) (W : O → ℂ)
    (hsum : Summable (fun y : O => fixedDualPhase c y * W y)) :
    letI : Finite (O ⧸ Ideal.span {(2 : O)}) :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
    ∑' y : O, fixedDualPhase c y * W y =
      ∑ r : O ⧸ Ideal.span {(2 : O)},
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) *
          ∑' w : O,
            W (GaussianShiftedPartition.representative 2 r + 2*w) := by
  let h2 : (2 : O) ≠ 0 := by norm_num
  let : Finite (O ⧸ Ideal.span {(2 : O)}) := finite_quotient_span h2
  let : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
  rw [GaussianAbelPartition.tsum_by_finite_fibers
    (Ideal.Quotient.mk (Ideal.span {2})) _ hsum]
  apply Finset.sum_congr rfl
  intro r hr
  calc
    _ =
        _ :=
      GaussianFiberEquiv.fiber_tsum 2 h2 r
        (GaussianShiftedPartition.representative 2 r)
        (GaussianShiftedPartition.representative_spec 2 r)
        (fun y => fixedDualPhase c y * W y)
    _ =
        _ := by
      apply tsum_congr
      intro w
      rw [fixedDualPhase_period_two]
    _ = _ := tsum_mul_left

end ActualEisensteinCubic

namespace OscSpecial

noncomputable def dualScale (η a b)  :=
  η * q a b / (4 * r η a b)

theorem abel_mass_dual_scale (a b) (hq : 0 < q a b)
    (F : ℝ → ℂ) (L)
    (hF : Tendsto (fun t : ℝ => (t : ℂ) * F t)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun η : ℝ => (η : ℂ) * F (dualScale η a b))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((4 / q a b : ℝ) * L)) := by
  have hscale := show Tendsto (fun η : ℝ => dualScale η a b) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) by
      have hcont : ContinuousAt (fun η => dualScale η a b) 0 := (show ContinuousAt (fun η => η * q a b) 0 by fun_prop).div (by
            change ContinuousAt
              (fun η => 4 * (1 + 3 * q a b * η ^ 2 / 16)) 0
            fun_prop) (by simp [r])
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa [dualScale] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact div_pos (mul_pos hη hq) (mul_pos (by norm_num) (by
            unfold r
            positivity))
  have hF' := hF.comp hscale
  have hrcont : ContinuousAt
      (fun η => ((4 * r η a b / q a b : ℝ) : ℂ)) 0 := by
    change ContinuousAt
      (fun η : ℝ => ((4 * (1 + 3 * q a b * η ^ 2 / 16) / q a b : ℝ) : ℂ)) 0
    fun_prop
  have hprod := (show Tendsto (fun η => ((4 * r η a b / q a b : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (4 / q a b : ℝ)) by simpa [r] using hrcont.tendsto.mono_left nhdsWithin_le_nhds).mul hF'
  exact hprod.congr' ((show ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η * F (dualScale η a b) = ((4 * r η a b / q a b : ℝ) : ℂ) * (dualScale η a b * F (dualScale η a b)) by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hrpos : 0 < r η a b := by
        unfold r
        positivity
      have hqC : (q a b : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hrC : (r η a b : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
      dsimp [dualScale]
      push_cast
      grind).mono fun η h => h.symm)
