module

public import NearlyMinimax.UniformPopulationBounds

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! Domain-uniform actual statistical pilot bounds. Analytic witnesses are
chosen before the extension domain, then transferred through the genuine
L² factorial kernel calculations and multilevel aggregation. -/

section
variable {d : ℕ} (C : ModelConstants d) [Nonempty (AnchoredIndex d C.order)]
  {θ : RegressionParameter d} (hθ : Admissible C θ) {D A : ℝ} (hD : 0 < D) (hA : 0 < A)
  (hv : ∀ n j : ℕ,
      ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ,
      m + anchoredDimension d C.order + 1 ≤ n →
      ∀ Λ : ℝ, 0 < Λ → Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
        variance (dyadicPolynomialPilot C n j x y m row) (sampleLaw θ n) ≤
          ((∑ i, |row i|) * D) ^ 2 *
            ∑ t : Fin (m + anchoredDimension d C.order + 1),
              ((t.val + 1).factorial : ℝ) *
                (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
                  preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (t.val + 1))
include hθ hD hA hv

theorem dyadicMultilevelErrorField_point_second_of_variance :
    ∀ n J L : ℕ, J ≤ L → ∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
      regularGridCell (by positivity) x =
        regularGridCell (k := (2 : ℕ) ^ L) (by positivity) z →
      ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m : ℕ → ℕ,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n) →
      ∀ Λ : ℝ, 0 < Λ →
      (∀ j : Fin (J + 1), Λ ≤ (n : ℝ) - (m j.val + anchoredDimension d C.order + 1) + 1) →
      (∫ t, dyadicMultilevelErrorField C θ n J y m t (x, z) ^ 2 ∂sampleLaw θ n) ≤
        4 * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) *
          dyadicMultilevelBudget (dyadicSeriesEnvelope C A Λ J m) J L := by
  have hpoint :
      ∀ n j L : ℕ, j ≤ L → ∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
        regularGridCell (k := (2 : ℕ) ^ L) (by positivity) x =
          regularGridCell (by positivity) z →
        ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m : ℕ,
        m + anchoredDimension d C.order + 1 ≤ n → ∀ Λ : ℝ, 0 < Λ →
        Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
        (∫ t, dyadicPilotErrorField C θ j y m t (x, z) ^ 2 ∂sampleLaw θ n) ≤
          (dyadicPilotRowCap d C.order j L * D) ^ 2 * dyadicPilotSeries C A Λ j m := by
    intro n j L hj x hx z hz hc y hy m hdegree Λ hΛ hΛn
    obtain ⟨hL2, hmean⟩ := dyadicPolynomialPilot_moment_facts C hθ n j hx y
      (dyadicPilotRow j x z) hdegree
    have h := hv n j x hx y hy m (dyadicPilotRow j x z) hdegree Λ hΛ hΛn
    rw [variance_eq_integral hL2.aemeasurable, hmean] at h
    apply h.trans
    change ((∑ i, |dyadicPilotRow j x z i|) * D) ^ 2 * dyadicPilotSeries C A Λ j m ≤ _
    apply mul_le_mul_of_nonneg_right _ (dyadicPilotSeries_nonneg C A Λ hΛ.le)
    apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hD.le)
    exact mul_le_mul_of_nonneg_right
      (dyadicPilotRow_sum_abs_le_fine_cell (ℓ := C.order) j hj hx hz hc.symm) hD.le
  intro n J L hJL x hx z hz hc y hy m hdegree Λ hΛ hΛn
  let H := dyadicSeriesEnvelope C A Λ J m
  have hH := dyadicSeriesEnvelope_nonneg C A hΛ.le J m
  let B := ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) *
    (((2 : ℝ) ^ L)⁻¹) ^ 2 * H
  let X (j : Fin (J + 1)) (t : Fin n → Observation d) :=
    dyadicPilotErrorField C θ j.val y (m j.val) t (x, z)
  have hX (j : Fin (J + 1)) :=
    (dyadicPilotErrorField_point_moment_facts C hθ n j.val hx z y (hdegree j)).1
  have hE (j : Fin (J + 1)) : (∫ t, X j t ^ 2 ∂sampleLaw θ n) ≤ B * ((2 : ℝ) ^ j.val) ^ 2 := by
    apply
      (hpoint n j.val L ((Nat.le_of_lt_succ j.isLt).trans hJL)
        x hx z hz hc y hy (m j.val) (hdegree j) Λ hΛ (hΛn j)).trans
    rw [dyadicPilotRowCap_square]
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_left (by
        have hnon := @dyadicPilotSeries_nonneg _ C A Λ hΛ.le j.val (m j.val)
        apply le_trans _ (dyadicSeriesEnvelope_level_le C A Λ J m j)
        exact le_mul_of_one_le_right hnon (le_max_left _ _)) (by positivity))
    ring
  have h := secondMoment_dyadic_sum_le X hX (by positivity) hE
  apply h.trans_eq
  dsimp [B, dyadicMultilevelBudget]
  ring

omit hv

omit hθ hD hA

theorem uniform_domain_common_dyadicMultilevel_bounds :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∀ U : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain U) θ →
      ∀ n J L : ℕ, J ≤ L → ∀ y : ℝ, |y| ≤ max C.holderBound 1 → ∀ m : ℕ → ℕ,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n) →
      ∀ Λ : ℝ, 0 < Λ →
      (∀ j : Fin (J + 1), Λ ≤ (n : ℝ) - (m j.val + anchoredDimension d C.order + 1) + 1) →
      (∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
        regularGridCell (by positivity) x =
          regularGridCell (k := (2 : ℕ) ^ L) (by positivity) z →
        (∫ t, dyadicMultilevelErrorField C θ n J y m t (x, z) ^ 2 ∂sampleLaw θ n) ≤
          4 * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) *
            dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L) ∧
      (∀ ν : Covariate d × Covariate d → ℝ,
        MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) →
        (∫ t, (∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
          ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) ^ 2 ∂sampleLaw θ n) ≤
          (4 * C.densityUpper ^ 2 * (2 : ℝ) ^ d *
            ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) *
              dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L / Λ) *
            (∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity))) := by
  letI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) :=
    inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  obtain ⟨D, A, hD, hA, hder⟩ := uniform_domain_admissible_dyadic_increment_all_derivative_bound
    (pilotModelConstants C) (pilotModelConstants C).holderBound_pos.le
  refine ⟨D, A, hD, hA, ?_⟩
  intro U θ hθ n J L hJL y hy m hdegree Λ hΛ hΛn
  let CE := (pilotModelConstants C).withDomain U
  letI : Nonempty (AnchoredIndex d CE.order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  have hθe : Admissible CE θ := by
    simpa only [pilotModelConstants_withDomain] using admissible_pilotModelConstants hθ
  have hd := hder U θ hθe
  have hr := dyadicIncrementKernel_raw_budget_of_derivative hθe hD hA hd
  constructor
  · intro x hx z hz hc
    exact dyadicMultilevelErrorField_point_second_of_variance CE hθe hD hA
      (dyadicPolynomialPilot_variance_of_derivative hθe hD hA hd)
      n J L hJL x hx z hz hc y hy m hdegree Λ hΛ hΛn
  · intro ν hν
    change
      (∫ t, (∫ w, ν w * dyadicMultilevelErrorField CE θ n J y m t w
        ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) ^ 2 ∂sampleLaw θ n) ≤
        (4 * CE.densityUpper ^ 2 * (2 : ℝ) ^ d *
          ((anchoredDimension d CE.order : ℝ) * D) ^ 2 * (d : ℝ) *
            dyadicMultilevelBudget (dyadicSeriesEnvelope CE A Λ J m) J L / Λ) *
          (∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity))
    let M := regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)
    let H := dyadicSeriesEnvelope CE A Λ J m
    have hH := dyadicSeriesEnvelope_nonneg CE A hΛ.le J m
    let I := ∫ w, ν w ^ 2 ∂M
    let B := CE.densityUpper ^ 2 * (2 : ℝ) ^ d *
      ((anchoredDimension d CE.order : ℝ) * D) ^ 2 * (d : ℝ) *
        (((2 : ℝ) ^ L)⁻¹) ^ 2 * (H / Λ) * I
    let X (j : Fin (J + 1)) (t : Fin n → Observation d) :=
      ∫ w, ν w * dyadicPilotErrorField CE θ j.val y (m j.val) t w ∂M
    have hf (j : Fin (J + 1)) := dyadicPilotErrorField_test_moment_facts CE hθe
      ((Nat.le_of_lt_succ j.isLt).trans hJL) hy (hdegree j) hν
    have hE (j : Fin (J + 1)) : (∫ t, X j t ^ 2 ∂sampleLaw θ n) ≤ B * ((2 : ℝ) ^ j.val) ^ 2 := by
      have h := dyadicPilotErrorField_test_variance_of_raw_budget hθe hD hA hr n j.val L ((Nat.le_of_lt_succ j.isLt).trans hJL) y hy
        (m j.val) (hdegree j) Λ hΛ (hΛn j) ν hν
      rw [variance_of_integral_eq_zero (hf j).1.aemeasurable (hf j).2] at h
      apply h.trans
      change (CE.densityUpper ^ 2 / dyadicPilotScale d (j.val - 1)) *
        ((dyadicPilotRowCap d CE.order j.val L * D) ^ 2 * dyadicPilotSeries CE A Λ j.val (m j.val)) * I ≤ _
      rw [dyadicPilotRowCap_square]
      calc
        _ = (CE.densityUpper ^ 2 * ((anchoredDimension d CE.order : ℝ) * D) ^ 2 *
            (d : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ 2 * ((2 : ℝ) ^ j.val) ^ 2) *
            (dyadicPilotScale d j.val / dyadicPilotScale d (j.val - 1)) *
            (dyadicPilotSeries CE A Λ j.val (m j.val) / dyadicPilotScale d j.val) * I := by
          field_simp [(dyadicPilotScale_pos d j.val).ne', (dyadicPilotScale_pos d (j.val - 1)).ne']
          <;> ring
        _ ≤ (CE.densityUpper ^ 2 * ((anchoredDimension d CE.order : ℝ) * D) ^ 2 *
            (d : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ 2 * ((2 : ℝ) ^ j.val) ^ 2) *
            ((2 : ℝ) ^ d) * (H / Λ) * I := by
          apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => sq_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            ((div_le_iff₀ (dyadicPilotScale_pos _ _)).mpr dyadicPilotScale_parent_ratio_le) (by positivity))
            (dyadicPilotSeries_div_scale_le_envelope CE A hΛ)
            (div_nonneg (dyadicPilotSeries_nonneg CE A Λ hΛ.le)
              (dyadicPilotScale_pos d j.val).le) (by positivity)
        _ = _ := by ring
    have h := secondMoment_dyadic_sum_le X (fun j => (hf j).1) (by positivity) hE
    have heq : (fun t => ∑ j, X j t) =
        (fun t => ∫ w, ν w * dyadicMultilevelErrorField CE θ n J y m t w ∂M) := by
      funext t
      exact (dyadicMultilevelErrorField_test_integral_sum hθe hJL hy hdegree hν t).symm
    have heqpoint (t : Fin n → Observation d) := congrFun heq t
    simp_rw [heqpoint] at h
    apply h.trans_eq
    dsimp [B, dyadicMultilevelBudget]
    ring

end

/-! Primitive pair-pilot assumptions derived from actual original-model
factorial lifts. All constants precede the extension domain; the paper's
allocated profile discharges every sample-degree guard. -/

variable {d : ℕ} {C : ModelConstants d} (hreg : highSmoothnessRegime C)

theorem uniform_domain_dyadic_pair_pilot_assumptions (hs : 1 < C.smoothness) :
    ∃ A Cp : ℝ, 0 < A ∧ 0 < Cp ∧
      ∀ U : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain U) θ →
      ∀ (n : ℝ), 0 < n → ∀ N J L : ℕ, J ≤ L → ∀ m : ℕ → ℕ,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ N) →
      ∀ Λ : ℝ, 0 < Λ → n / 12 ≤ Λ →
      (∀ j : Fin (J + 1), Λ ≤ (N : ℝ) - (m j.val + anchoredDimension d C.order + 1) + 1) →
      PairPilotAssumptions θ ((2 : ℕ) ^ L) (by positivity) (sampleLaw θ N)
        (dyadicPopulationCoefficients C θ J m)
        (fun z w => twoScalarPilotVector (dyadicMultilevelErrorField C θ N J 0 m z w)
          (dyadicMultilevelErrorField C θ N J 1 m z w))
        Cp (dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L)
        (Cp ^ 2 * dyadicMultilevelBudget
          (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L / n) := by
  letI : Nonempty (AnchoredIndex d C.order) := anchoredIndex_nonempty_of_one_lt_smoothness hs
  obtain ⟨D, A, hD, hA, hb⟩ := uniform_domain_common_dyadicMultilevel_bounds C
  obtain ⟨Cp₀, hCp₀, hbar⟩ := uniform_domain_admissible_dyadicPopulationCoefficients_supported_bound hs
  let point := 4 * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ)
  let test := 4 * C.densityUpper ^ 2 * (2 : ℝ) ^ d *
    ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ)
  let Cp := max Cp₀ (max 1 (5 * point + 72 * test + 1))
  have hp0 : 0 ≤ point := by positivity
  have ht0 : 0 ≤ test := by positivity
  have hC1 : 1 ≤ Cp := (le_max_left _ _).trans (le_max_right _ _)
  have hCall : 5 * point + 72 * test + 1 ≤ Cp := (le_max_right _ _).trans (le_max_right _ _)
  have hCp := zero_lt_one.trans_le hC1
  have hpoint : 5 * point ≤ Cp := by bound
  have htest : 72 * test ≤ Cp ^ 2 := by
    have hc : 72 * test ≤ Cp := by linarith only [hCall, hp0]
    nlinarith
  refine ⟨A, Cp, hA, hCp, ?_⟩
  intro U θ hθ n hn N J L hJL m hdegree Λ hΛ hΛn hΛdegree
  let CU := C.withDomain U
  letI : Nonempty (AnchoredIndex d CU.order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  let := sampleLaw_isProbability CU θ hθ N
  let := designLaw_isProbability CU θ hθ
  let W := dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (dyadicSeriesEnvelope_nonneg _ _ hΛ.le _ _)
  have hy0 : |(0 : ℝ)| ≤ max C.holderBound 1 := by
    simp
  have hy1 : |(1 : ℝ)| ≤ max C.holderBound 1 := by simp
  have hbounds (y : ℝ) (hy : |y| ≤ max C.holderBound 1) :=
    hb U θ hθ N J L hJL y hy m hdegree Λ hΛ hΛdegree
  have hcubes : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ), w.1 ∈ unitCube d ∧ w.2 ∈ unitCube d := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae
      (designLaw_cube_ae θ), (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae
      (designLaw_cube_ae θ)] with w hx hz
    simp [*]
  have hf (y : ℝ) (w : Covariate d × Covariate d) (hx : w.1 ∈ unitCube d) :
      MemLp (fun t => dyadicMultilevelErrorField CU θ N J y m t (w.1, w.2)) 2 (sampleLaw θ N) ∧
        (∫ t, dyadicMultilevelErrorField CU θ N J y m t (w.1, w.2) ∂sampleLaw θ N) = 0 := by
    let := sampleLaw_isProbability CU θ hθ N
    have hf (j : Fin (J + 1)) := dyadicPilotErrorField_point_moment_facts CU hθ N j.val hx w.2 y (hdegree j)
    refine ⟨memLp_finsetSum _ (fun j _ => (hf j).1), ?_⟩
    unfold dyadicMultilevelErrorField
    rw [integral_finsetSum Finset.univ (fun j _ => (hf j).1.integrable (by norm_num))]
    simp [*]
  have hsections : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell (k := (2 : ℕ) ^ L) (by positivity)) w ≠ 0 →
        MemLp (fun z => dyadicMultilevelErrorField C θ N J 0 m z w) 2 (sampleLaw θ N) ∧
        MemLp (fun z => dyadicMultilevelErrorField C θ N J 1 m z w) 2 (sampleLaw θ N) := by
    filter_upwards [hcubes] with w hw _
    exact ⟨(hf 0 w hw.1).1, (hf 1 w hw.1).1⟩
  have henergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell (k := (2 : ℕ) ^ L) (by positivity)) w ≠ 0 →
        (∫ z, dyadicMultilevelErrorField C θ N J 0 m z w ^ 2 ∂sampleLaw θ N) ≤ point * W ∧
        (∫ z, dyadicMultilevelErrorField C θ N J 1 m z w ^ 2 ∂sampleLaw θ N) ≤ point * W := by
    filter_upwards [hcubes] with w hw hs
    have hc : regularGridCell (by positivity) w.1 =
        regularGridCell (k := (2 : ℕ) ^ L) (by positivity) w.2 := by
      by_contra h
      apply hs
      simp [sameLabelKernel, h]
    exact ⟨(hbounds 0 hy0).1 w.1 hw.1 w.2 hw.2 hc,
      (hbounds 1 hy1).1 w.1 hw.1 w.2 hw.2 hc⟩
  have hcenter : ∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity),
      (∫ z, dyadicMultilevelErrorField C θ N J 0 m z w ∂sampleLaw θ N) = 0 ∧
      (∫ z, dyadicMultilevelErrorField C θ N J 1 m z w ∂sampleLaw θ N) = 0 := by
    filter_upwards [regularPairDesignMeasure_cube_ae hθ (by positivity)] with w hw
    exact ⟨(hf 0 w hw.1).2, (hf 1 w hw.1).2⟩
  let μ' := sampleLaw θ N
  let k := ((2 : ℕ) ^ L)
  have hk : 0 < k := by positivity
  let a := dyadicMultilevelErrorField C θ N J 0 m
  let b := dyadicMultilevelErrorField C θ N J 1 m
  have hp :
      PairPilotAssumptions θ k hk μ' (dyadicPopulationCoefficients C θ J m) (fun x w => twoScalarPilotVector (a x w)
        (b x w))
        Cp W (6 * (test * W / Λ)) := by
    refine ⟨hCp.le, hW, (dyadicPopulationCoefficients_measurable θ hθ J m), twoScalarPilotVector_measurable
      (dyadicMultilevelErrorField_joint_measurable hθ hdegree)
      (dyadicMultilevelErrorField_joint_measurable hθ hdegree), ((hbar U θ hθ J L hJL m).mono
      (fun _ hw hs => (hw hs).trans (le_max_left _ _))), ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hsections] with w hw hs
      exact twoScalarPilotVector_memLp (hw hs).1 (hw hs).2
    · filter_upwards [hsections, henergy] with w hw he hs
      exact (twoScalarPilotVector_second_le (hw hs).1 (hw hs).2 (he hs).1 (he hs).2).trans
        (by nlinarith)
    · filter_upwards [regularPairDesignMeasure_ae_of_supported hsections, hcenter] with w hw hc
      exact twoScalarPilotVector_mean_zero hw.1 hw.2 hc.1 hc.2
    · positivity
    · intro v hv
      exact twoScalarPilotVector_test_second_le
        (div_nonneg (mul_nonneg ht0 hW) hΛ.le) (dyadicMultilevelErrorField_envelope_weighted_integrable hθ
          hJL hy0 hdegree) (dyadicMultilevelErrorField_envelope_weighted_integrable hθ hJL hy1
          hdegree) (fun v hv => (dyadicMultilevelErrorField_envelope_test_moment_facts hθ hJL hy0
          hdegree v hv).1) (fun v hv => (dyadicMultilevelErrorField_envelope_test_moment_facts hθ hJL
          hy1 hdegree v hv).1) (hbounds 0 hy0).2 (hbounds 1 hy1).2 hv
  exact hp.mono_lam (by
      have hm := mul_le_mul_of_nonneg_right htest hW
      have hden := mul_le_mul_of_nonneg_left hΛn (mul_nonneg (sq_nonneg Cp) hW)
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ ((div_pos hn (by norm_num)).trans_le hΛn) hn).mpr
      nlinarith)

include hreg

/-- The actual paper profile produces the primitive pair assumptions under
original sample laws, uniformly over every extension domain. No degree,
covariance, or pilot-budget inequality is an input to this endpoint. -/
theorem uniform_domain_eventually_allocated_pair_pilot_assumptions :
    ∃ A Cp : ℝ, 0 < A ∧ 0 < Cp ∧ ∀ C₀ C_D : ℝ, 0 < C₀ → 0 < C_D →
      ∀ᶠ n : ℕ in atTop, ∀ U : ExtensionDomain d, ∀ θ : RegressionParameter d,
      Admissible (C.withDomain U) θ →
      PairPilotAssumptions θ ((2 : ℕ) ^ paperAllocatedFinestLevel C (C₀ * C_D) n)
        (by positivity) (sampleLaw θ (threeBlockSize n))
        (dyadicPopulationCoefficients C θ
          (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
          (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n))
        (fun z w => twoScalarPilotVector
          (dyadicMultilevelErrorField C θ (threeBlockSize n)
            (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
            0 (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) z w)
          (dyadicMultilevelErrorField C θ (threeBlockSize n)
            (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
            1 (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) z w))
        Cp (paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n)
        (Cp ^ 2 * paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n / (n : ℝ)) := by
  obtain ⟨A, Cp, hA, hCp, hp⟩ := uniform_domain_dyadic_pair_pilot_assumptions hreg.1
  refine ⟨A, Cp, hA, hCp, ?_⟩
  intro C₀ C_D hC hD
  have hH := mul_pos hC hD
  have hg :=
    tendsto_natCast_atTop_atTop.eventually
      ((eventually_paper_allocated_grid_guard hreg hH).mono fun _ h => h.2)
  filter_upwards [hg, eventually_paper_degree_three_block_guards C hreg.1 (paperUpperShift C) (paperUpperSaddle_pos hreg) hH,
    eventually_ge_atTop (6 : ℕ)] with n hg hdeg h6
  intro U θ hθ
  let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n
  let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n
  have hn : 0 < (n : ℝ) := by positivity
  have hΛ := (hdeg 0 (Nat.zero_le _)).2.1
  have hd (j : Fin (J + 1)) :=
    (hdeg j.val (Nat.le_of_lt_succ j.isLt)).1
  have hΛd (j : Fin (J + 1)) : (threeBlockSize n : ℝ) / 2 ≤ (threeBlockSize n : ℝ) -
      (m j.val + anchoredDimension d C.order + 1) + 1 := by
    simpa only [paperDyadicTotalDegree, Nat.cast_add, Nat.cast_one, m] using
      (hdeg j.val (Nat.le_of_lt_succ j.isLt)).2.2
  refine hp U θ hθ n hn (threeBlockSize n) J
    (paperAllocatedFinestLevel C (C₀ * C_D) n) hg m hd
    ((threeBlockSize n : ℝ) / 2) hΛ ?_ hΛd
  have hf := threeBlockSize_fraction h6
  linarith

/-! The exact original sharp minimax upper bound. All constants and the
sample cutoff precede the extension-domain quantifier. The estimator consists
only of observable factorial lifts and the stabilized pair statistic. -/

theorem paper_upper_sharp_estimator :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (U : ExtensionDomain d) (n : ℕ), n₀ ≤ n → ∃ T : Estimator d n,
        ∀ θ, Admissible (C.withDomain U) θ →
          meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (K * paperUpperScale C n) := by
  obtain ⟨A, Cp, hA, hCp, hp⟩ := uniform_domain_eventually_allocated_pair_pilot_assumptions hreg
  let C₀ := max 1 (12 * paperPilotMomentFactor (pilotModelConstants C) A)
  let C_D := max 1 (4 * paperDegreeSlope C)
  have hC : 1 ≤ C₀ := le_max_left _ _
  have hD : 1 ≤ C_D := le_max_left _ _
  have hCpos := zero_lt_one.trans_le hC
  have hDpos := zero_lt_one.trans_le hD
  let H := C₀ * C_D
  have hH := mul_pos hCpos hDpos
  obtain ⟨_, B, _, hB, hpop⟩ := uniform_domain_allocated_population_pair_witnesses hreg hH
  obtain ⟨S, hS, hscale⟩ := paper_allocated_risk_scale_upper C hreg hH
  let K := Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) *
    paperAllocatedMasterConstant C B * S
  have hW := ((paperAllocatedPilotBudget_tends_zero (pilotModelConstants C) hreg A C₀ C_D hC hD
    (le_max_right _ _)
    (le_max_right _ _)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
  have hall : ∀ᶠ n : ℕ in atTop, ∀ U : ExtensionDomain d,
      ∃ T : Estimator d n, ∀ θ, Admissible (C.withDomain U) θ →
        meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (K * paperUpperScale C n) := by
    filter_upwards [hp C₀ C_D hCpos hDpos, hpop, hscale, hW,
      eventually_paper_allocated_master_rate C hreg hH B,
      eventually_ge_atTop (6 : ℕ)] with n hpn hpopn hscalen hWn hmastern hn6
    intro U
    let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n
    let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) H n
    let k := (2 : ℕ) ^ paperAllocatedFinestLevel C H n
    let W := paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n
    let c := dyadicRawCoefficients C (threeBlockSize n) J m
    have hmc : Measurable (fun z : (Fin (threeBlockSize n) → Observation d) ×
        (Covariate d × Covariate d) => c z.1 z.2) :=
      by
        let n := threeBlockSize n
        have h0 := dyadicRawPilotSum_joint_measurable C n J m 0
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
        apply measurable_pi_iff.mpr
        intro i
        fin_cases i
        · exact measurable_const
        · exact measurable_const.add (h0.sub (dyadicRawPilotSum_joint_measurable C n J m 1))
        · exact h0.neg
    refine ⟨coefficientPairEstimator (C.withDomain U) k (by positivity) hmc, ?_⟩
    intro θ hθ
    let bar := dyadicPopulationCoefficients C θ J m
    let η := dyadicNoiseCoefficients C θ (threeBlockSize n) J m
    have heq : c = pairPilotCoefficient bar η := by
      funext z w
      change
        dyadicRawCoefficients C (threeBlockSize n) J m z w = dyadicPopulationCoefficients C θ J m w +
          dyadicNoiseCoefficients C θ (threeBlockSize n) J m z w
      ext i
      fin_cases i <;>
        simp [dyadicRawCoefficients, dyadicPopulationCoefficients, dyadicNoiseCoefficients,
          twoScalarPilotVector_coordinates, dyadicMultilevelErrorField_eq_raw_sub_population] <;> ring
    have hpopulation := hpopn U θ hθ
    have hr := coefficientPairEstimator_rms_bound hθ hn6 k
      (by positivity) hmc heq (hpn U θ hθ) (Filter.Eventually.of_forall hpopulation.2.1) hpopulation.2.2.2
    apply hr.trans
    apply ENNReal.ofReal_mono
    have hm := hmastern W (paperAllocatedPilotBudget_nonneg (pilotModelConstants C) A C₀ C_D n) hWn
    have hPC : 0 ≤ Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hm hPC
    have h2 := mul_le_mul_of_nonneg_left hscalen (mul_nonneg hPC
      (paperAllocatedMasterConstant_pos C B).le)
    refine le_trans h1 <| Eq.trans_le ?_ <| LE.le.trans_eq h2 ?_
    · ring
    · ring
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hall
  refine ⟨K, mul_pos (mul_pos
      (Real.sqrt_pos.mpr (pairRateSquaredConstant_pos C hCp.le (by norm_num) (by norm_num)))
      (paperAllocatedMasterConstant_pos C B)) hS, max 2 n₀, le_max_left _ _, ?_⟩
  intro U n hn
  exact hn₀ n ((le_max_right _ _).trans hn) U

omit hreg

end NearlyMinimax
