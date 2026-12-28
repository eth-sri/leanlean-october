module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02
public import NearlyMinimax.Part27
public import NearlyMinimax.Part28
public import RoughRegime.Part01

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
def elementarySmoothness (C : ModelConstants d) := min C.smoothness 1

theorem regular_grid_cell_corner_le (k hk x) (hx : x ∈ unitCube d) (i) :
    regularGridCorner k (regularGridCell k hk x) i ≤ x i :=
  by
  have hkr : 0 < (k : ℝ) := by positivity
  have hfloor := Nat.floor_le (mul_nonneg hkr.le ((hx i).1))
  have hmin : ((min ⌊k * (x i)⌋₊ (k - 1) : ℕ) : ℝ) ≤ ⌊k * (x i)⌋₊ := by
    simp
  apply (div_le_iff₀ hkr).2
  change min _ (k - 1) ≤ (x i) * k
  nlinarith

theorem regular_grid_same_cell_radius (k hk x y) (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    (hcell : regularGridCell k hk x = regularGridCell k hk y) (i) :
    |x i - y i| ≤ 1 / k := by
  have hx' := regular_grid_cell_radius k hk x hx i
  have hy' := regular_grid_cell_radius k hk y hy i
  grind [regular_grid_cell_corner_le]

theorem regular_grid_same_cell_regression_difference
    (C θ) (hθ : Admissible C θ)
    (k hk x y)
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    (hcell : regularGridCell k hk x = regularGridCell k hk y) :
    |θ.regression x - θ.regression y| ≤
      2 * (d + 1) * C.holderBound *
        (Real.sqrt d * (1 / k)) ^ elementarySmoothness C := by
  apply ((by
    rcases hθ with ⟨_, _, _, _, ⟨F, hcube, hreg, hNorm⟩, _, _, _⟩
    have hm := RoughRegime.Model.holderBall_spatial_modulus _
      C.smoothness (2 * C.holderBound)
      (mul_nonneg (by norm_num) C.holderBound_pos.le)
      (euclideanExtension_mem_holderBall C F hreg hNorm)
      (euclideanPoint x) (euclideanPoint y) hx hy
    have hdiff : euclideanPoint x - euclideanPoint y = euclideanPoint (x - y) :=
      by rfl
    rw [hdiff, euclideanPoint_norm] at hm
    simp [euclideanExtension, hcube x hx, hcube y hy] at hm
    unfold elementarySmoothness
    linarith : |θ.regression x - θ.regression y| ≤
    2 * (d + 1) * C.holderBound *
      euclideanNorm (x - y) ^ elementarySmoothness C)).trans
  apply mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by unfold euclideanNorm; positivity) (euclideanNorm_le_coordinate_radius _ _
    (by positivity) (regular_grid_same_cell_radius k hk x y hx hy hcell))
      ((lt_min C.smoothness_pos (by norm_num))).le)
  exact mul_nonneg (by positivity) C.holderBound_pos.le

/-- The probability of each explicit regular-grid label under the actual
admissible design law. -/
def regularGridProbability (θ k hk)
    (c : Fin d → Fin k) :=
  (designLaw θ).real (regularGridCell k hk ⁻¹' {c})

theorem regularGridProbability_nonneg (θ k hk) (c : Fin d → Fin k) :
    0 ≤ regularGridProbability θ k hk c := measureReal_nonneg

theorem regularGridProbability_sum (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k hk) :
    ∑ c, regularGridProbability θ k hk c = 1 := by
  letI := designLaw_isProbability C θ hθ
  unfold regularGridProbability
  have he := sum_measureReal_preimage_singleton (μ := designLaw θ)
    Finset.univ
    fun c hc => measurableSet_singleton c |>.preimage (regular_grid_cell_measurable k hk)
  simp_all

/-- The original density cap gives domination by scaled cube volume. -/
theorem admissible_designLaw_le_cubeVolume (C θ) (hθ : Admissible C θ) :
    designLaw θ ≤ ENNReal.ofReal C.densityUpper • cubeVolume d := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hθ.2.2.1] with x hx
  exact ENNReal.ofReal_le_ofReal hx.2

/-- Each cell fiber, restricted to the cube, lies in a closed coordinate
box of side `1/k`. The right-boundary convention preserves this bound. -/
theorem regular_grid_fiber_volume_le (k hk c) :
    cubeVolume d (regularGridCell k hk ⁻¹' {c}) ≤ ENNReal.ofReal (1 / k) ^ d := by
  rw [cubeVolume, Measure.restrict_apply ((measurableSet_singleton c).preimage (regular_grid_cell_measurable k hk))]
  let a : Covariate d := fun i => regularGridCorner k c i
  let b : Covariate d := fun i => regularGridCorner k c i + 1 / k
  have hsub : regularGridCell k hk ⁻¹' {c} ∩ unitCube d ⊆ Icc a b := by
    intro x hx
    have hcell : regularGridCell k hk x = c := hx.1
    have hr i : |x i - regularGridCorner k c i| ≤ 1 / k := by
      simpa [hcell] using regular_grid_cell_radius k hk x hx.2 i
    constructor
    · intro i
      grind [regular_grid_cell_corner_le]
    · intro i
      grind
  apply (measure_mono hsub).trans_eq
  rw [Real.volume_Icc_pi]
  have hside i : b i - a i = 1 / k := by ring
  simp_all

theorem regularGridProbability_cap (C θ) (hθ : Admissible C θ) (k hk)
    (c : Fin d → Fin k) :
    regularGridProbability θ k hk c ≤ C.densityUpper / k ^ d := by
  convert (by
    have hdom := Measure.le_iff.1 (admissible_designLaw_le_cubeVolume C θ hθ)
      _
      ((measurableSet_singleton c).preimage (regular_grid_cell_measurable k hk))
    rw [Measure.smul_apply, smul_eq_mul] at hdom
    have hcap : designLaw θ (regularGridCell k hk ⁻¹' {c}) ≤
        ENNReal.ofReal C.densityUpper * ENNReal.ofReal (1 / k) ^ d := by
      apply hdom.trans
      gcongr
      exact regular_grid_fiber_volume_le k hk c
    have hu : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
    apply (ENNReal.toReal_mono (by finiteness) hcap).trans_eq
    simp_all : regularGridProbability θ k hk c ≤ C.densityUpper * (1 / k) ^ d) using 1 <;> rw [div_pow] <;> ring

abbrev LocalPilotIndex (d ℓ) :=
  Sum (AnchoredIndex d ℓ × AnchoredIndex d ℓ) (Sum (AnchoredIndex d ℓ) (AnchoredIndex d ℓ))

def dyadicPilotScale (d j) := ((2 : ℝ) ^ j) ^ d

theorem dyadicPilotScale_pos (d j) : 0 < dyadicPilotScale d j := by
  unfold dyadicPilotScale
  positivity

def dyadicPilotCell (j) (x : Covariate d) :=
  {z | regularGridCell _ (by positivity) z =
    regularGridCell (2 ^ j) (by positivity) x}

theorem dyadicPilotCell_measurable (j) (x : Covariate d) :
    MeasurableSet (dyadicPilotCell j x) :=
  measurableSet_eq_fun (regular_grid_cell_measurable _ _) measurable_const

theorem dyadicAnchoredFeature_measurable (j x)
    (γ : AnchoredIndex d ℓ) : Measurable fun z => dyadicAnchoredFeature j x z γ := ((anchoredMonomial_continuous γ).comp (by fun_prop)).measurable

def dyadicPilotScalar (j x)
    (a : LocalPilotIndex d ℓ) (z : Observation d) :=
  match a with
  | Sum.inl (γ, δ) => dyadicAnchoredFeature j x z.1 γ * dyadicAnchoredFeature j x z.1 δ
  | Sum.inr (Sum.inl γ) => z.2 * dyadicAnchoredFeature j x z.1 γ
  | Sum.inr (Sum.inr γ) => dyadicAnchoredFeature j x z.1 γ

/-- The actual raw coordinates: normalized Gram, response vector, and
constant-response vector. Their mean is taken under the original law. -/
def dyadicPilotFeature (j x)
    (a : LocalPilotIndex d ℓ) (z : Observation d) :=
  dyadicPilotScale d j * (Prod.fst ⁻¹' dyadicPilotCell j x).indicator
    (dyadicPilotScalar j x a) z

theorem dyadicPilotFeature_measurable (j x)
    (a : LocalPilotIndex d ℓ) : Measurable (dyadicPilotFeature j x a) :=
  measurable_const.mul (((by
    cases a with
    | inl a =>
      exact ((dyadicAnchoredFeature_measurable j x a.1).comp measurable_fst).mul
        ((dyadicAnchoredFeature_measurable j x a.2).comp measurable_fst)
    | inr a =>
      cases a with
      | inl γ =>
        exact measurable_snd.mul
          ((dyadicAnchoredFeature_measurable j x γ).comp measurable_fst)
      | inr γ => exact (dyadicAnchoredFeature_measurable j x γ).comp measurable_fst : Measurable (dyadicPilotScalar j x a))).indicator
    (measurable_fst (dyadicPilotCell_measurable j x)))

theorem dyadicPilotScalar_abs_bound (j x)
    (a : LocalPilotIndex d ℓ) (z) (hx : x ∈ unitCube d)
    (hz : z.1 ∈ unitCube d) (hc : z.1 ∈ dyadicPilotCell j x) :
    |dyadicPilotScalar j x a z| ≤ 1 + |z.2| := by
  have dyadicAnchoredFeature_abs_le_one (γ : AnchoredIndex d ℓ) : |dyadicAnchoredFeature j x z.1 γ| ≤ 1 := by
    apply anchoredMonomial_abs_le_one
    intro i
    have hr := regular_grid_same_cell_radius _ _ z.1 x hz hx hc i
    have hk : 0 < (2 : ℝ) ^ j := by positivity
    have he : (2 ^ j : ℕ) = (2 : ℝ) ^ j := by simp
    rw [he] at hr
    simpa using (mul_le_mul_of_nonneg_left hr hk.le).trans_eq (by field_simp)
  have hb := dyadicAnchoredFeature_abs_le_one
  cases a with
  | inl a =>
    change |dyadicAnchoredFeature j x z.1 a.1 * dyadicAnchoredFeature j x z.1 a.2| ≤ _
    rw [abs_mul]
    apply (mul_le_mul (hb a.1) (hb a.2) (abs_nonneg _) (by norm_num)).trans
    simp
  | inr a =>
    cases a with
    | inl γ =>
      change |z.2 * dyadicAnchoredFeature j x z.1 γ| ≤ _
      simpa using (mul_le_mul_of_nonneg_left (hb γ) (abs_nonneg z.2)).trans (by linarith)
    | inr γ => exact (hb γ).trans (by simp)

/-- Exact geometric support and the paper's raw feature envelope. -/
theorem dyadicPilotFeature_abs_bound (j x)
    (a : LocalPilotIndex d ℓ) (z) (hx : x ∈ unitCube d)
    (hz : z.1 ∈ unitCube d) :
    |dyadicPilotFeature j x a z| ≤ dyadicPilotScale d j *
      (Prod.fst ⁻¹' dyadicPilotCell j x).indicator
        (fun z : Observation d => 1 + |z.2|) z := by
  by_cases hc : z.1 ∈ dyadicPilotCell j x
  · have hc' : z ∈ Prod.fst ⁻¹' dyadicPilotCell j x := hc
    simp [dyadicPilotFeature, indicator_of_mem hc', abs_of_pos (dyadicPilotScale_pos d j)]
    exact mul_le_mul_of_nonneg_left (by grind [dyadicPilotScalar_abs_bound])
      (dyadicPilotScale_pos d j).le
  · simp [dyadicPilotFeature, hc]

theorem dyadicPilotFeature_memLp_two (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (a : LocalPilotIndex d ℓ) :
    MemLp (dyadicPilotFeature j x a) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  have hd : MemLp (fun z : Observation d => dyadicPilotScale d j * (1 + |z.2|))
      2 _ := ((memLp_const (1 : ℝ)).add (observationLaw_response_memLp_two C θ hθ).norm).const_mul _
  apply hd.mono' (dyadicPilotFeature_measurable j x a).aestronglyMeasurable
  filter_upwards [observationLaw_cube_ae C θ hθ] with z hz
  apply (dyadicPilotFeature_abs_bound j x a z hx hz).trans
  by_cases hc : z.1 ∈ dyadicPilotCell j x <;> simp [hc]
  exact mul_nonneg (dyadicPilotScale_pos d j).le (by positivity)

def dyadicPilotMomentConstant (C : ModelConstants d) :=
  2 * (1 + responseSecondBound C) * C.densityUpper

/-- The order-independent raw coordinate budget `C_g K_j` follows from
the actual cell volume, design density cap, and conditional error moment. -/
theorem dyadicPilotFeature_second_le (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (a : LocalPilotIndex d ℓ) :
    ∫ z, dyadicPilotFeature j x a z ^ 2 ∂observationLaw θ ≤
      dyadicPilotMomentConstant C * dyadicPilotScale d j := by
  let := observationLaw_isProbability C θ hθ
  have hy : MemLp (fun z => |z.2|) 2 (observationLaw θ) := (observationLaw_response_memLp_two C θ hθ).norm
  have hfirst : ∫ z, dyadicPilotFeature j x a z ^ 2 ∂observationLaw θ ≤
      dyadicPilotScale d j ^ 2 *
        (2 * (1 + responseSecondBound C) * (designLaw θ).real (dyadicPilotCell j x)) := by
    apply (integral_mono_ae (dyadicPilotFeature_memLp_two C θ hθ j x hx a).integrable_sq ((((memLp_const (1 : ℝ)).add hy).integrable_sq.indicator
      (measurable_fst (dyadicPilotCell_measurable j x))).const_mul _) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (observationLaw_localized_response_energy_le C θ hθ _
        (dyadicPilotCell_measurable j x)) (sq_nonneg _)
    · filter_upwards [observationLaw_cube_ae C θ hθ] with z hz
      have hb := dyadicPilotFeature_abs_bound j x a z hx hz
      by_cases hc : z.1 ∈ dyadicPilotCell j x
      · have hc' : z ∈ Prod.fst ⁻¹' dyadicPilotCell j x := hc
        simp [indicator_of_mem hc'] at hb ⊢
        simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      simp_all
  have hmass : (designLaw θ).real (dyadicPilotCell j x) ≤ C.densityUpper / dyadicPilotScale d j := by
    convert regularGridProbability_cap C θ hθ _ (by positivity)
      (regularGridCell (2 ^ j) (by positivity) x) using 1 <;>
      simp [dyadicPilotCell, regularGridProbability, Set.preimage, dyadicPilotScale]
  have hfactor : 0 ≤ dyadicPilotScale d j ^ 2 * (2 * (1 + responseSecondBound C)) := by
    have := responseSecondBound_pos C
    positivity
  have hm := mul_le_mul_of_nonneg_left hmass hfactor
  have heq : dyadicPilotScale d j ^ 2 * (2 * (1 + responseSecondBound C)) *
      (C.densityUpper / dyadicPilotScale d j) =
      dyadicPilotMomentConstant C * dyadicPilotScale d j := by
    grind [dyadicPilotMomentConstant]
  linarith

def dyadicPilotPopulation (θ : RegressionParameter d) (j : ℕ) (x : Covariate d) :
    LocalPilotIndex d ℓ → ℝ := fun a => ∫ z, dyadicPilotFeature j x a z ∂observationLaw θ

section
open Matrix
def gridAffine (k c) (w : Covariate d) :=
  regularGridCorner k c + (k : ℝ)⁻¹ • w

def gridClosedBox (k) (c : Fin d → Fin k) :=
  Icc (regularGridCorner k c) (regularGridCorner k c + fun _ => (k : ℝ)⁻¹)

def gridAffineEquiv (k) (hk : 0 < k) (c : Fin d → Fin k) :=
  ((Homeomorph.smul (Units.mk0 (k : ℝ)⁻¹ (by positivity))).trans
    (Homeomorph.addLeft (regularGridCorner k c))).toMeasurableEquiv

@[simp] theorem gridAffineEquiv_apply (k hk c) (w : Covariate d) : gridAffineEquiv k hk c w = gridAffine k c w := rfl

theorem gridAffine_preimage_box (k) (hk : 0 < k) (c) :
    gridAffine k c ⁻¹' gridClosedBox k c = unitCube d := by
  ext w
  change (∀ i, regularGridCorner k c i ≤ regularGridCorner k c i + (k : ℝ)⁻¹ * w i) ∧
    (∀ i, regularGridCorner k c i + (k : ℝ)⁻¹ * w i ≤ regularGridCorner k c i + (k : ℝ)⁻¹) ↔
    ∀ i, 0 ≤ w i ∧ w i ≤ 1
  constructor
  all_goals simp_all

theorem gridClosedBox_subset_cube (k) (hk : 0 < k)
    (c) : gridClosedBox k c ⊆ unitCube d := by
  intro z hz i
  use (regular_grid_corner_mem_cube k hk c i).1.trans (hz.1 i)
  apply (hz.2 i).trans
  change c i / k + (k : ℝ)⁻¹ ≤ 1
  have he : c i / k + (k : ℝ)⁻¹ = (c i + 1) / k := by ring
  exact he ▸ (div_le_one (by positivity)).2 (by exact_mod_cast by simp)

/-- The Jacobian is the exact number of regular-grid cells. -/
theorem gridAffine_map_cubeVolume (k) (hk : 0 < k) (c) :
    (cubeVolume d).map (gridAffine k c) =
      ENNReal.ofReal (k ^ d) • volume.restrict (gridClosedBox k c) := by
  let e := gridAffineEquiv k hk c
  have hpre : e ⁻¹' gridClosedBox k c = unitCube d := gridAffine_preimage_box k hk c
  have h := e.restrict_map volume (gridClosedBox k c)
  rw [hpre] at h
  change (volume.restrict _).map e = _
  rw [← h]
  change (volume.map (gridAffine k c)).restrict _ = _
  rw [(by
    have hkr : 0 < (k : ℝ) := by positivity
    rw [show gridAffine k c = (fun z => regularGridCorner k c + z) ∘
      fun w => (k : ℝ)⁻¹ • w by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume (inv_ne_zero hkr.ne'),
      Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
    simp : (volume : Measure (Covariate d)).map (gridAffine k c) =
    ENNReal.ofReal (k ^ d) • volume), Measure.restrict_smul]

theorem gridAffine_integral (k) (hk : 0 < k) (c)
    (f : Covariate d → ℝ) :
    ∫ w, f (gridAffine k c w) ∂cubeVolume d =
      k ^ d * ∫ z in gridClosedBox k c, f z := by
  have h := integral_map_equiv (μ := cubeVolume d) (gridAffineEquiv k hk c) f
  simp at h
  rw [← h]
  change ∫ z, f z ∂(cubeVolume d).map (gridAffine k c) = _
  rw [gridAffine_map_cubeVolume k hk c, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem gridAffine_ae_pullback (k) (hk : 0 < k) (c)
    {P : Covariate d → Prop} (hP : ∀ᵐ z ∂cubeVolume d, P z) :
    ∀ᵐ w ∂cubeVolume d, P (gridAffine k c w) := by
  apply ae_of_ae_map (gridAffineEquiv k hk c).measurable.aemeasurable
  exact gridAffine_map_cubeVolume k hk c ▸ Measure.ae_smul_measure
    (ae_restrict_of_ae_restrict_of_subset (gridClosedBox_subset_cube k hk c) hP) _

def gridNormalizedAnchor (k) (hk : 0 < k) (x : Covariate d) : Covariate d :=
  fun i => k * (x i - regularGridCorner k (regularGridCell k hk x) i)

theorem gridNormalizedAnchor_mem_cube (k hk x) (hx : x ∈ unitCube d) : gridNormalizedAnchor k hk x ∈ unitCube d := by
  have hkr : 0 < (k : ℝ) := by positivity
  intro i
  constructor
  · exact mul_nonneg hkr.le (sub_nonneg.mpr (regular_grid_cell_corner_le k hk x hx i))
  · exact (mul_le_mul_of_nonneg_left (abs_le.mp (regular_grid_cell_radius k hk x hx i)).2 hkr.le).trans_eq (by field_simp)

theorem dyadicAnchoredFeature_affine (j x w)
    (γ : AnchoredIndex d ℓ) :
    dyadicAnchoredFeature j x
      (gridAffine (2 ^ j) (regularGridCell _ (by positivity) x) w) γ =
      anchoredFeature (gridNormalizedAnchor (2 ^ j) (by positivity) x) w γ := by
  unfold dyadicAnchoredFeature anchoredFeature
  congr 1
  funext i
  simp only [gridAffine, gridNormalizedAnchor, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (2 : ℝ) ^ j ≠ 0 := by positivity
  grind

theorem regular_grid_index_eq_of_box (k hk) (c : Fin k) (z)
    (hlo : (c : ℝ) / k ≤ z) (hhi : z < c / k + (k : ℝ)⁻¹) :
    regularGridIndex k hk z = c := by
  have hkr : 0 < (k : ℝ) := by positivity
  have hz : 0 ≤ z := (div_nonneg (Nat.cast_nonneg _) hkr.le).trans hlo
  have hf : ⌊k * z⌋₊ = c.val := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor
    · have h := (div_le_iff₀ hkr).mp hlo
      nlinarith
    · have h := mul_lt_mul_of_pos_left hhi hkr
      have he : k * (c / k + (k : ℝ)⁻¹) = c + 1 := by field_simp
      linarith
  apply Fin.ext
  change min _ _ = c.val
  omega

theorem regular_grid_fiber_restrict (k hk c) :
    (cubeVolume d).restrict (regularGridCell k hk ⁻¹' {c}) =
      volume.restrict (gridClosedBox k c) := by
  rw [cubeVolume, Measure.restrict_restrict
    ((measurableSet_singleton c).preimage (regular_grid_cell_measurable k hk))]
  exact Measure.restrict_congr_set ((by
    have hfaces : ∀ᵐ z : Covariate d ∂volume,
        ∀ i, z i ≠ regularGridCorner k c i + (k : ℝ)⁻¹ := by
      rw [ae_all_iff]
      intro i
      apply ae_iff.mpr
      simp
      exact Measure.pi_eval_preimage_null _ (measure_singleton _)
    filter_upwards [hfaces] with z hz
    apply propext
    constructor
    · intro hzcell
      have hc : regularGridCell k hk z = c := hzcell.1
      constructor <;> intro i
      · simpa [hc] using regular_grid_cell_corner_le k hk z hzcell.2 i
      · have h := (abs_le.mp (regular_grid_cell_radius k hk z hzcell.2 i)).2
        simp only [hc] at h
        simpa using (by linarith : z i ≤ regularGridCorner k c i + 1 / k)
    · intro hzbox
      refine ⟨?_, gridClosedBox_subset_cube k hk c hzbox⟩
      funext i
      apply regular_grid_index_eq_of_box k hk _ _ (hzbox.1 i)
      exact lt_of_le_of_ne (hzbox.2 i) (hz i)))

/-- The original cell integral, with the exact Jacobian and boundary convention. -/
theorem regular_grid_cell_integral (k hk c)
    (f : Covariate d → ℝ) :
    k ^ d * ∫ z in regularGridCell k hk ⁻¹' {c}, f z ∂cubeVolume d =
      ∫ w, f (gridAffine k c w) ∂cubeVolume d := by
  grind [regular_grid_fiber_restrict, gridAffine_integral]
end

section
open Polynomial RoughRegime.Upper RoughRegime.MatrixUpper
open scoped Matrix.Norms.L2Operator

/-- Exponential decay parameter corresponding to the paper's exponent. -/
theorem exp_neg_exteriorTau (a b) (ha : 0 < a) (hab : a < b) :
    Real.exp (-exteriorTau ((a + b) / (b - a))) =
      (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
  have hslt : Real.sqrt a < Real.sqrt b := by gcongr
  rw [exteriorTau_sqrt_ratio a b ha hab, Real.exp_neg, Real.exp_log (by
    positivity), inv_div]

/-- The inverse-series convergence ratio equals `exp(-τ)`. -/
theorem inverse_ratio_exterior_exponent (a b) (ha : 0 < a) (hab : a < b) :
    intervalRho a b = Real.exp (-exteriorTau ((a + b) / (b - a))) := (exp_neg_exteriorTau a b ha hab).symm

/-- Integer powers of the convergence ratio have the manuscript's exponential form. -/
theorem inverse_ratio_pow (a b) (ha : 0 < a) (hab : a < b) (m : ℕ) :
    intervalRho a b ^ m = Real.exp (-m * exteriorTau ((a + b) / (b - a))) := by
  have inverse_ratio_exterior_exponent : intervalRho a b = Real.exp (-exteriorTau ((a + b) / (b - a))) := ((by
      have hslt : Real.sqrt a < Real.sqrt b := by gcongr
      rw [exteriorTau_sqrt_ratio a b ha hab, Real.exp_neg, Real.exp_log (by
      positivity), inv_div] : Real.exp (-exteriorTau ((a + b) / (b - a))) =
      (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a))).symm
  rw [inverse_ratio_exterior_exponent, ← Real.exp_nat_mul]
  simp

/-- A positive constant independent of truncation degree. -/
def reciprocalErrorConstant (a b) :=
  2 / intervalGeometricMean a b * intervalRho a b / (1 - intervalRho a b)

open RoughRegime.CombinedPolynomial RoughRegime.CombinedAnalytic

/-- The entry-variable type for the current matrix and its single parent. -/
abbrev parentInverseVariables (r) := Variables r fun _ : Fin 1 => r

/-- Exact free-entry polynomial implementing the manuscript's single-parent truncation. -/
def parentInverseEntryPolynomial (a b : ℝ) (r m : ℕ) (i j : Fin r) :
    MvPolynomial (parentInverseVariables r) ℝ :=
  truncationEntryPolynomial r _ a b i j m

/-- Evaluating the free-entry polynomials gives `P_m(A,C)`. -/
def parentInversePolynomial (a b)
    (A C : Matrix (Fin r) _ ℝ) (m) :=
  truncationMatrix a b A (fun _ : Fin 1 => C) m

/-- The concrete matrix is evaluation of its entry polynomials for arbitrary matrices. -/
theorem parentInversePolynomial_eval (a b A C m i j) :
    parentInversePolynomial a b A C m i j =
      MvPolynomial.eval (entryValuation A fun _ => C)
        (parentInverseEntryPolynomial a b r m i j) := rfl

/-- A finite positive constant independent of matrix entries and truncation degree. -/
def parentInverseErrorConstant (a b r) :=
  2 ^ (r + 1) * (intervalGeometricMean a b ^ (r + 1))⁻¹ *
    ∑' k : ℕ, (k + 1 : ℕ) ^ r * intervalRho a b ^ k

/-- Scalar-matrix conjugation as an algebra homomorphism. -/
def matrixSimilarity [Fintype n] [DecidableEq n]
    (Q : (Matrix n n ℝ)ˣ) : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℝ where
  toFun A := Q * A * (↑Q⁻¹ : Matrix n n ℝ)
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by grind
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp

/-- Every matrix polynomial commutes with similarity. -/
theorem aeval_matrixSimilarity {n : Type*} [Fintype n] [DecidableEq n]
    (Q) (A : Matrix n n ℝ) (P : ℝ[X]) :
    Polynomial.aeval (matrixSimilarity Q A) P = matrixSimilarity Q (Polynomial.aeval A P) := Polynomial.aeval_algHom_apply _ A P

/-- The operator norm under similarity gains only its condition-number factor. -/
theorem matrixSimilarity_norm_le [Fintype n] [DecidableEq n]
    (Q) (A : Matrix n n ℝ) :
    ‖matrixSimilarity Q A‖ ≤ ‖(Q : Matrix n n ℝ)‖ * ‖(↑Q⁻¹ : Matrix n n ℝ)‖ * ‖A‖ := by
  calc
    _ ≤ _ := norm_mul_le _ _
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

open RoughRegime.MatrixDeterminant

/-- The parent reciprocal determinant formal series is similarity invariant. -/
theorem kernelSeries_det_matrixSimilarity [Fintype n] [DecidableEq n]
    (a b Q) (A : Matrix n n ℝ) :
    (kernelSeries a b (matrixSimilarity Q A)).det = (kernelSeries a b A).det := by
  rw [(by
    ext i j k
    change coefficientMatrix k _ i j =
      coefficientMatrix k _ i j
    rw [coefficientMatrix_mul_constant, coefficientMatrix_constant_mul]
    exact congrArg (fun M => M i j)
      (aeval_matrixSimilarity Q A _) : kernelSeries a b (matrixSimilarity Q A) =
    PowerSeries.C.mapMatrix (Q : Matrix n n ℝ) * kernelSeries a b A *
      PowerSeries.C.mapMatrix (↑Q⁻¹ : Matrix n n ℝ))]
  have h := Matrix.det_units_conj
    (Units.map (PowerSeries.C.mapMatrix : Matrix n n ℝ →+* Matrix n n _).toMonoidHom Q)
    (kernelSeries a b A)
  simp_all

/-- The determinant-cleared fitted increment numerator from (Udef-increment). -/
def incrementNumerator [Fintype n] [DecidableEq n]
    (G C T : Matrix n n ℝ) (β βminus) :=
  C.det • β - G.mulVec (T.mulVec (C.adjugate.mulVec βminus))

/-- The adjugate identity proves (U5-identity) for every invertible current and parent matrix. -/
theorem incrementNumerator_identity [Fintype n] [DecidableEq n]
    (G C T : Matrix n n ℝ) (hG : G.det ≠ 0) (hC : C.det ≠ 0) (β βminus) :
    C.det⁻¹ • G⁻¹.mulVec (incrementNumerator G C T β βminus) =
      G⁻¹.mulVec β - T.mulVec (C⁻¹.mulVec βminus) := by
  rw [incrementNumerator, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG), Matrix.one_mulVec,
    smul_sub, smul_smul, inv_mul_cancel₀ hC, one_smul]
  simp [Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- The cleared numerator preserves the increment cancellation before approximation. -/
theorem incrementNumerator_factorization [Fintype n] [DecidableEq n]
    (G C T) (hG : G.det ≠ 0) (hC : C.det ≠ 0) (β βminus : n → ℝ) :
    incrementNumerator G C T β βminus =
      C.det • G.mulVec (G⁻¹.mulVec β - T.mulVec (C⁻¹.mulVec βminus)) := by
  have hunitG := isUnit_iff_ne_zero.mpr hG
  have hid := incrementNumerator_identity G C T hG hC β βminus
  simpa [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hC, Matrix.mul_nonsing_inv G hunitG] using congrArg (fun v => C.det • G.mulVec v) hid

/-- Positive-interval spectrum proves nonzero determinant, without an invertibility hypothesis. -/
theorem spectral_det_ne_zero [Fintype n] [DecidableEq n]
    (a b) (ha : 0 < a) (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hSpec : spectrum ℝ A ⊆ Set.Icc a b) : A.det ≠ 0 := by
  rw [hA.det_eq_prod_eigenvalues]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact ne_of_gt (ha.trans_le (hSpec (hA.eigenvalues_mem_spectrum_real i)).1)

/-- A Hermitian matrix with positive interval spectrum has operator norm at most the upper endpoint. -/
theorem spectral_norm_le [Fintype n] [DecidableEq n]
    (a b) (ha : 0 < a) (hab : a < b) (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hSpec : spectrum ℝ A ⊆ Set.Icc a b) : ‖A‖ ≤ b := by
  rw [← cfc_id ℝ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
  apply norm_cfc_le (by linarith)
  intro x hx
  have h := hSpec hx
  simpa [abs_of_nonneg (ha.le.trans h.1)] using h.2

end

section
open MvPolynomial
/-- Current and parent matrix entries together with their regression and density vector moments. -/
abbrev incrementVariables (r) := parentInverseVariables r ⊕ Bool × Bool × Fin r

def currentVariableMatrix (r) : Matrix (Fin r) (Fin r) (MvPolynomial (parentInverseVariables r) ℝ) :=
  fun i j => X (Sum.inl (i, j))

def parentVariableMatrix (r) : Matrix (Fin r) (Fin r) (MvPolynomial (parentInverseVariables r) ℝ) :=
  fun i j => X (Sum.inr ⟨0, (i, j)⟩)

def vectorMoment (r) (parent response : Bool) (i : Fin r) :
    MvPolynomial (incrementVariables r) ℝ := X (Sum.inr (parent, response, i))

def rawNumeratorPolynomial (r) (T : Matrix (Fin r) (Fin r) ℝ)
    (response : Bool) (i : Fin r) : MvPolynomial (incrementVariables r) ℝ :=
  rename Sum.inl (parentVariableMatrix r).det * vectorMoment r false response i -
    ∑ j, ∑ k, ∑ l,
      rename Sum.inl (currentVariableMatrix r i j) * C (T j k) *
      rename Sum.inl ((parentVariableMatrix r).adjugate k l) * vectorMoment r true response l

/-- The exact determinant-cleared numerator, affine in the formal response `y`. -/
def numeratorPolynomial (r T y i) :=
  rawNumeratorPolynomial r T false i - C y * rawNumeratorPolynomial r T true i

def incrementEntryPolynomial (r) (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (y : ℝ) (m : ℕ) (i : Fin r) : MvPolynomial (incrementVariables r) ℝ :=
  ∑ j, rename Sum.inl (parentInverseEntryPolynomial a b r m i j) * numeratorPolynomial r T y j

private theorem determinant_degree_le {V n } [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial V ℝ)) (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ Fintype.card n := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ hσ
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
  calc
    _ ≤ ∑ _i : n, 1 := Finset.sum_le_sum (by grind)
    _ = _ := by simp

private theorem adjugate_degree_le (r)
    (M : Matrix _ _ (MvPolynomial V ℝ))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) (i j : Fin r) :
    (M.adjugate i j).totalDegree ≤ r - 1 := by
  cases r with
  | zero => simp
  | succ k =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hz : ((-1 : MvPolynomial V ℝ) ^ (j.val + i.val)).totalDegree ≤ 0 := by
      simpa using MvPolynomial.totalDegree_pow (-1 : MvPolynomial V ℝ) _
    have hd := determinant_degree_le (M.submatrix j.succAbove i.succAbove) fun i j => hM _ _
    simp_all

/-- The complete free-moment increment has the paper's degree bound `m+r+1`. -/
theorem incrementEntryPolynomial_degree (r) [NeZero r] (a b T y m i) :
    (incrementEntryPolynomial r a b T y m i).totalDegree ≤ m + r + 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  apply (MvPolynomial.totalDegree_mul _ _).trans
  exact (Nat.add_le_add ((MvPolynomial.totalDegree_rename_le _ _).trans
    ((by
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simp
      apply MvPolynomial.totalDegree_finsetSum_le
      grind [RoughRegime.CombinedPolynomial.combinedCoefficientPolynomial_degree] : (parentInverseEntryPolynomial a b r m i j).totalDegree ≤ m)))
    ((by
      apply (MvPolynomial.totalDegree_sub _ _).trans
      have rawNumeratorPolynomial_degree (response) : (rawNumeratorPolynomial r T response j).totalDegree ≤ r + 1 := by
        apply (MvPolynomial.totalDegree_sub _ _).trans
        apply max_le
        · apply (MvPolynomial.totalDegree_mul _ _).trans
          apply Nat.add_le_add
          · apply (MvPolynomial.totalDegree_rename_le _ _).trans
            simpa using determinant_degree_le (parentVariableMatrix r) (by simp [parentVariableMatrix])
          · simp [vectorMoment]
        · apply MvPolynomial.totalDegree_finsetSum_le
          intro j' hj
          apply MvPolynomial.totalDegree_finsetSum_le
          intro k hk
          apply MvPolynomial.totalDegree_finsetSum_le
          intro l hl
          have hadj' := (MvPolynomial.totalDegree_rename_le
            (Sum.inl : parentInverseVariables r → incrementVariables r) _).trans (adjugate_degree_le r (parentVariableMatrix r) (by simp [parentVariableMatrix]) k l)
          have hA : (rename Sum.inl (currentVariableMatrix r j j') :
              MvPolynomial (incrementVariables r) ℝ).totalDegree ≤ 1 := by simp [currentVariableMatrix]
          have h1 := MvPolynomial.totalDegree_mul
            (rename Sum.inl (currentVariableMatrix r j j') : MvPolynomial (incrementVariables r) ℝ) (C (T j' k))
          have h2 := MvPolynomial.totalDegree_mul
            (rename Sum.inl (currentVariableMatrix r j j') * C (T j' k) : MvPolynomial (incrementVariables r) ℝ)
            (rename Sum.inl ((parentVariableMatrix r).adjugate k l))
          have h3 := MvPolynomial.totalDegree_mul
            (rename Sum.inl (currentVariableMatrix r j j') * C (T j' k) *
              rename Sum.inl ((parentVariableMatrix r).adjugate k l)) (vectorMoment r true response l)
          simp at h1
          have hv : (vectorMoment r true response l).totalDegree = 1 := by simp [vectorMoment]
          have hr := NeZero.ne r
          omega
      apply max_le (rawNumeratorPolynomial_degree false)
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simpa using rawNumeratorPolynomial_degree true))).trans_eq (by omega)

def rawIncrementEntryPolynomial (r) (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (response : Bool) (m : ℕ) (i : Fin r) : MvPolynomial (incrementVariables r) ℝ :=
  ∑ j, rename Sum.inl (parentInverseEntryPolynomial a b r m i j) *
    rawNumeratorPolynomial r T response j

open RoughRegime.CombinedPolynomial

/-- Evaluation substitutes the current and parent Gram entries and the two vector families. -/
def incrementValuation (A C : Matrix (Fin r) (Fin r) ℝ)
    (U V : Bool → Fin r → ℝ) : incrementVariables r → ℝ
  | Sum.inl x => entryValuation A (fun _ => C) x
  | Sum.inr (parent, response, i) => if parent then V response i else U response i

open scoped Matrix.Norms.L2Operator

/-- The exact polynomial propagates any explicitly supplied small-increment bound to U5(2). -/
theorem incrementEntryPolynomial_error [NeZero r]
    (a b) (ha : 0 < a) (hab : a < b)
    (A C T) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hSpecA : spectrum ℝ A ⊆ Set.Icc a b) (hSpecC : spectrum ℝ C ⊆ Set.Icc a b)
    (Q R : (Matrix _ _ ℝ)ˣ) (χ)
    (hχ : ‖(Q : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ)
    (U V y ε)
    (hδ : ‖(EuclideanSpace.equiv _ ℝ).symm
      ((matrixSimilarity Q A)⁻¹.mulVec (U false - y • U true) -
        T.mulVec ((matrixSimilarity R C)⁻¹.mulVec (V false - y • V true)))‖ ≤ ε)
    (m) :
    let G := matrixSimilarity Q A
    let Cminus := matrixSimilarity R C
    ‖(EuclideanSpace.equiv _ ℝ).symm
      ((fun i => eval (incrementValuation G Cminus U V)
          (incrementEntryPolynomial r a b T y m i)) -
        (G⁻¹.mulVec (U false - y • U true) -
          T.mulVec (Cminus⁻¹.mulVec (V false - y • V true))))‖ ≤
      χ ^ 2 * b ^ (r + 1) * parentInverseErrorConstant a b r * ε *
        (m + 1 : ℕ) ^ r *
        Real.exp (-m * exteriorTau ((a + b) / (b - a))) := by
  have incrementEntryPolynomial_eval (A C i) : eval (incrementValuation A C U V) (incrementEntryPolynomial r a b T y m i) =
    (parentInversePolynomial a b A C m).mulVec
      (incrementNumerator A C T (U false - y • U true) (V false - y • V true)) i := by
    have numeratorPolynomial_eval (i) : eval (incrementValuation A C U V) (numeratorPolynomial r T y i) =
      incrementNumerator A C T (U false - y • U true) (V false - y • V true) i := by
      have rawNumeratorPolynomial_eval (response) : eval (incrementValuation A C U V) (rawNumeratorPolynomial r T response i) =
        incrementNumerator A C T (U response) (V response) i := by
        let f := MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation A fun _ : Fin 1 => C)
        have hm : f.mapMatrix (parentVariableMatrix r) = C := by
          ext j k
          simp [f, parentVariableMatrix, entryValuation]
        have hd : eval (incrementValuation A C U V)
            (rename Sum.inl (parentVariableMatrix r).det) = C.det := by
          rw [MvPolynomial.eval_rename]
          change f _ = C.det
          rw [f.map_det, hm]
        have ha k l : eval (incrementValuation A C U V)
            (rename Sum.inl ((parentVariableMatrix r).adjugate k l)) = C.adjugate k l := by
          rw [MvPolynomial.eval_rename]
          change f _ = C.adjugate k l
          have h := congrArg (fun M => M k l) (f.map_adjugate (parentVariableMatrix r))
          simp_all
        simp only [rawNumeratorPolynomial, eval_sub, eval_mul, eval_sum, eval_C, hd, ha]
        simp [vectorMoment, incrementValuation, currentVariableMatrix, entryValuation]
        simp only [incrementNumerator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [numeratorPolynomial, eval_sub, eval_mul, eval_C,
        rawNumeratorPolynomial_eval, rawNumeratorPolynomial_eval]
      simp [incrementNumerator, Matrix.mulVec_sub, Matrix.mulVec_smul]
      ring
    simp only [incrementEntryPolynomial, eval_sum, eval_mul, numeratorPolynomial_eval]
    simp_rw [MvPolynomial.eval_rename]
    rfl
  simp_rw [incrementEntryPolynomial_eval]
  let β := U false - y • U true
  let βminus := V false - y • V true
  have hχ0 := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ
  have hb := ha.trans hab
  have hM : 0 < parentInverseErrorConstant a b r := by
    have hr := RoughRegime.Upper.intervalRho_pos a b ha hab
    have hr1 := RoughRegime.Upper.intervalRho_lt_one a b ha hab
    have hg : 0 < RoughRegime.Upper.intervalGeometricMean a b :=
      Real.sqrt_pos.mpr (by nlinarith)
    have ht := by
      apply (RoughRegime.SeriesBounds.weighted_geometric_summable r _ hr hr1).tsum_pos fun k => by positivity 0
      simp
    unfold parentInverseErrorConstant
    positivity
  have hsmall : ‖(EuclideanSpace.equiv _ ℝ).symm
      _‖ ≤
      χ * b ^ (r + 1) * ε := ((by
        dsimp
        let G := matrixSimilarity Q A
        let Cminus := matrixSimilarity R C
        let δ := G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)
        have hb := ha.trans hab
        have hnG : ‖G‖ ≤ χ * b := by
          apply (matrixSimilarity_norm_le Q A).trans
          apply (mul_le_mul_of_nonneg_right hχ (norm_nonneg A)).trans
          exact mul_le_mul_of_nonneg_left (by grind [spectral_norm_le]) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ)
        have hdC : |Cminus.det| ≤ b ^ r := by
          rw [show Cminus.det = C.det from Matrix.det_units_conj R C]
          simpa using (by
            rw [hC.det_eq_prod_eigenvalues, Finset.abs_prod]
            calc
              ∏ i, |hC.eigenvalues i| ≤ ∏ _i : (Fin r), b := by
                apply Finset.prod_le_prod₀
                · simp
                · intro i hi
                  have h := hSpecC (hC.eigenvalues_mem_spectrum_real i)
                  grind
              _ = _ := by simp)
        rw [incrementNumerator_factorization G Cminus T (by
          rw [show G.det = A.det from Matrix.det_units_conj Q A]
          exact spectral_det_ne_zero a b ha A hA hSpecA) (by
          rw [show Cminus.det = C.det from Matrix.det_units_conj R C]
          exact spectral_det_ne_zero a b ha C hC hSpecC)]
        change ‖Cminus.det • (EuclideanSpace.equiv _ ℝ).symm _‖ ≤ _
        rw [norm_smul]
        calc
          _ ≤
              _ :=
            mul_le_mul hdC (G.l2_opNorm_mulVec ((EuclideanSpace.equiv _ ℝ).symm δ)) (norm_nonneg _) (by positivity)
          _ ≤ b ^ r * (χ * b * ‖(EuclideanSpace.equiv _ ℝ).symm δ‖) :=
            by gcongr
          _ = _ := by ring : let G := matrixSimilarity Q A
      let Cminus := matrixSimilarity R C
      ‖(EuclideanSpace.equiv _ ℝ).symm (incrementNumerator G Cminus T β βminus)‖ ≤
        χ * b ^ (r + 1) * ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus))‖)).trans
        (by gcongr)
  apply ((by
    dsimp
    let G := matrixSimilarity Q A
    let Cminus := matrixSimilarity R C
    let N := incrementNumerator G Cminus T β βminus
    have hG : G.det ≠ 0 := by
      rw [show G.det = A.det from Matrix.det_units_conj Q A]
      exact spectral_det_ne_zero a b ha A hA hSpecA
    have hCm : Cminus.det ≠ 0 := by
      rw [show Cminus.det = C.det from Matrix.det_units_conj R C]
      exact spectral_det_ne_zero a b ha C hC hSpecC
    rw [← incrementNumerator_identity G Cminus T hG hCm β βminus, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
    apply ((parentInversePolynomial a b G Cminus m - Cminus.det⁻¹ • G⁻¹).l2_opNorm_mulVec
      ((EuclideanSpace.equiv _ ℝ).symm N)).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      ((by
        have hdet : (matrixSimilarity R C).det = C.det := Matrix.det_units_conj R C
        rw [hdet, (by
          change (Q * A * (↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ))⁻¹ =
            Q * A⁻¹ * (↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ)
          simp [Matrix.mul_inv_rev, Matrix.mul_assoc] : (matrixSimilarity Q A)⁻¹ = matrixSimilarity Q A⁻¹), (by
            rw [parentInversePolynomial, parentInversePolynomial,
              RoughRegime.CombinedAnalytic.truncationMatrix_eq_scaled_sum, RoughRegime.CombinedAnalytic.truncationMatrix_eq_scaled_sum]
            simp [(by
              rw [RoughRegime.CombinedAnalytic.combinedSeries, RoughRegime.CombinedAnalytic.combinedSeries, map_mul, (by
                apply PowerSeries.ext
                intro k
                have kernelSeries_coefficient (A : Matrix (Fin r) (Fin r) ℝ) : RoughRegime.MatrixDeterminant.coefficientMatrix k (RoughRegime.MatrixDeterminant.kernelSeries a b A) =
                  Polynomial.aeval A (RoughRegime.MatrixDeterminant.kernelCoefficientPolynomial a b k) := by
                  ext i j
                  simp [RoughRegime.MatrixDeterminant.coefficientMatrix, RoughRegime.MatrixDeterminant.kernelSeries]
                have RoughRegime.CombinedAnalytic.matrixSeries_coefficient (K : Matrix (Fin r) (Fin r) _) : PowerSeries.coeff k (RoughRegime.CombinedAnalytic.matrixSeries K) = RoughRegime.MatrixDeterminant.coefficientMatrix k K := PowerSeries.coeff_mk ..
                rw [RoughRegime.CombinedAnalytic.matrixSeries_coefficient, PowerSeries.coeff_map, RoughRegime.CombinedAnalytic.matrixSeries_coefficient,
                  kernelSeries_coefficient, kernelSeries_coefficient]
                simp [aeval_matrixSimilarity] : RoughRegime.CombinedAnalytic.matrixSeries (RoughRegime.MatrixDeterminant.kernelSeries a b (matrixSimilarity Q A)) =
                PowerSeries.map (matrixSimilarity Q).toRingHom (RoughRegime.CombinedAnalytic.matrixSeries (RoughRegime.MatrixDeterminant.kernelSeries a b A)))]
              simp only [Fin.prod_univ_one, kernelSeries_det_matrixSimilarity]
              congr 1
              apply PowerSeries.ext
              intro k
              have matrixSimilarity_scalar (x) : matrixSimilarity Q (Matrix.scalar (Fin r) x) = Matrix.scalar (Fin r) x := (matrixSimilarity Q).commutes x
              simpa using (matrixSimilarity_scalar _).symm : RoughRegime.CombinedAnalytic.combinedSeries a b (matrixSimilarity Q A) (fun _ : Fin 1 => matrixSimilarity R C) =
              PowerSeries.map (matrixSimilarity Q).toRingHom (RoughRegime.CombinedAnalytic.combinedSeries a b A fun _ : Fin 1 => C))] : parentInversePolynomial a b (matrixSimilarity Q A) (matrixSimilarity R C) m =
            matrixSimilarity Q (parentInversePolynomial a b A C m)), ← map_smul, ← map_sub]
        apply (matrixSimilarity_norm_le Q _).trans
        apply (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans
        apply (mul_le_mul_of_nonneg_left ((by
          have h := RoughRegime.CombinedAnalytic.matrix_determinant_truncation_error
            a b ha hab A hA hSpecA (fun _ : Fin 1 => C) (by tauto) (by grind) m
          simp only [Fin.sum_univ_one, Fin.prod_univ_one] at h
          apply h.trans_eq
          grind [inverse_ratio_pow, parentInverseErrorConstant] : ‖C.det⁻¹ • A⁻¹ - parentInversePolynomial a b A C m‖ ≤
          parentInverseErrorConstant a b r * (m + 1 : ℕ) ^ r *
            Real.exp (-m * exteriorTau ((a + b) / (b - a))))) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ)).trans_eq
        ring))
      (norm_nonneg _) : let G := matrixSimilarity Q A
  let Cminus := matrixSimilarity R C
  let N := incrementNumerator G Cminus T β βminus
  ‖(EuclideanSpace.equiv _ ℝ).symm
    ((parentInversePolynomial a b G Cminus m).mulVec N -
      (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)))‖ ≤
    χ * parentInverseErrorConstant a b r * (m + 1 : ℕ) ^ r *
      Real.exp (-m * exteriorTau ((a + b) / (b - a))) *
      ‖(EuclideanSpace.equiv (Fin r) ℝ).symm N‖)).trans
  apply (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq
  ring
end

section
open Polynomial
section ChebyshevPerturbation
variable {R : Type*} [Ring R] [Algebra ℝ R]

def matrixChebyshevT (x : R) (n : ℕ) := aeval x (Chebyshev.T ℝ n)
def matrixChebyshevU (x : R) (n) := aeval x (Chebyshev.U ℝ n)

/-- The forcing term for Chebyshev polynomials at two possibly noncommuting matrices. -/
def chebyshevForcing (x y : R) (j) :=
  if j = 0 then y - x else 2 * (y - x) * matrixChebyshevT y j

def chebyshevResponse (x) (f : ℕ → R) (n) :=
  ∑ j ∈ Finset.range n, matrixChebyshevU x (n - 1 - j) * f j

/-- Exact discrete variation of constants; no commutativity of the two arguments is assumed. -/
theorem matrixChebyshevT_perturbation_identity (x y : R) (n) :
    matrixChebyshevT y n - matrixChebyshevT x n =
      chebyshevResponse x (chebyshevForcing x y) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [matrixChebyshevT, chebyshevResponse]
  | one => simp [matrixChebyshevT, chebyshevResponse, chebyshevForcing, matrixChebyshevU]
  | more n hn hn1 =>
    have matrixChebyshevT_recurrence (x : R) : matrixChebyshevT x (n + 2) = 2 * x * matrixChebyshevT x (n + 1) - matrixChebyshevT x n := by
      unfold matrixChebyshevT
      simp [map_ofNat]
    have chebyshevResponse_recurrence (f : ℕ → R) : chebyshevResponse x f (n + 2) =
      2 * x * chebyshevResponse x f (n + 1) - chebyshevResponse x f n + f (n + 1) := by
      unfold chebyshevResponse
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      simp only [show (n : ℤ) + 2 - 1 - n = 1 by ring,
        show (n : ℤ) + 2 - 1 - (n + 1) = 0 by ring,
        show (n : ℤ) + 1 - 1 - n = 0 by ring]
      simp only [matrixChebyshevU, Chebyshev.U_zero, Chebyshev.U_one,
        map_one, map_mul, map_ofNat, aeval_X, one_mul]
      change ∑ j ∈ Finset.range n, matrixChebyshevU x _ * f j +
        2 * x * f n + f _ =
        2 * x * (∑ j ∈ Finset.range n, matrixChebyshevU x _ * f j + f n) -
          ∑ j ∈ Finset.range n, matrixChebyshevU x _ * f j + f _
      have hindex j : n + 2 - 1 - j = (n : ℤ) + 1 - 1 - j + 1 := by ring
      have matrixChebyshevU_recurrence (n) : matrixChebyshevU x (n + 1) = 2 * x * matrixChebyshevU x n - matrixChebyshevU x (n - 1) := by
        unfold matrixChebyshevU
        rw [Chebyshev.U_add_one]
        simp [map_ofNat]
      simp_rw [hindex, matrixChebyshevU_recurrence]
      have hindex' j : n + 1 - 1 - j - 1 = (n : ℤ) - 1 - j := by ring
      simp_rw [hindex']
      simp [sub_mul, mul_assoc, ← Finset.mul_sum]
      noncomm_ring
    rw [matrixChebyshevT_recurrence, matrixChebyshevT_recurrence,
      chebyshevResponse_recurrence, ← hn, ← hn1]
    simp [chebyshevForcing]
    noncomm_ring

end ChebyshevPerturbation

/-- A finite positive weighted geometric constant; it is independent of polynomial degree. -/
def perturbationConstant (η : ℝ) := ∑' k : ℕ, (k + 1 : ℕ) * η ^ k

theorem perturbationConstant_pos (η) (hη : 0 < η) (hη1 : η < 1) :
    0 < perturbationConstant η := by
  have hs : Summable fun k => (k + 1 : ℕ) * η ^ k := by
    simpa using RoughRegime.SeriesBounds.weighted_geometric_summable 1 η hη hη1
  apply hs.tsum_pos fun k => by positivity 0
  simp

/-- Discrete Gronwall majorant with a second-order convolution kernel. -/
theorem recurrence_exponential_majorant (u : ℕ → ℝ) (η δ)
    (hη : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ * perturbationConstant η ≤ 1)
    (hu : ∀ n, u n ≤ 1 + 2 * δ *
      ∑ j ∈ Finset.range n, (n - j : ℕ) * u j) (n) :
    η ^ n * u n ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hterm j (hj : j ∈ Finset.range n) :
        η ^ n * ((n - j : ℕ) * u j) ≤
          2 * ((n - j : ℕ) * η ^ (n - j)) := by
      have hp : η ^ n = η ^ (n - j) * η ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hj))]
      calc
        _ = (n - j : ℕ) * η ^ (n - j) * (η ^ j * u j) := by grind
        _ ≤ (n - j : ℕ) * η ^ (n - j) * 2 :=
          by simp_all
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    have hpow : η ^ n ≤ 1 := pow_le_one₀ hη.le hη1.le
    calc
      _ ≤ η ^ n * (1 + 2 * δ * ∑ j ∈ Finset.range n, (n - j : ℕ) * u j) :=
        by simp_all
      _ = η ^ n + 2 * δ * ∑ j ∈ Finset.range n,
          η ^ n * ((n - j : ℕ) * u j) := by rw [← Finset.mul_sum]; ring
      _ ≤ 1 + 2 * δ * ∑ j ∈ Finset.range n,
          2 * ((n - j : ℕ) * η ^ (n - j)) :=
        by gcongr
      _ = _ := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ 1 + 4 * δ * perturbationConstant η :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
          ((by
            have hs : Summable fun k => (k + 1 : ℕ) * η ^ k := by
              simpa using RoughRegime.SeriesBounds.weighted_geometric_summable 1 η hη hη1
            rw [← Finset.sum_range_reflect]
            have he j (hj : j ∈ Finset.range n) : n - (n - 1 - j) = j + 1 := by
              grind
            calc
              _ = ∑ j ∈ Finset.range n, (j + 1 : ℕ) * η ^ (j + 1) := by
                apply Finset.sum_congr rfl
                simp_all
              _ ≤ _ := by
                apply Finset.sum_le_sum
                intro j hj
                calc
                  _ = (j + 1 : ℕ) * η ^ j * η := by ring
                  _ ≤ (j + 1 : ℕ) * η ^ j * 1 :=
                    by gcongr
                  _ = _ := by ring
              _ ≤ _ := hs.sum_le_tsum _ fun k hk => by positivity : ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * η ^ (n - j) ≤ perturbationConstant η)) (by positivity))
      _ ≤ 2 := by linarith

section ChebyshevNorm
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]

private theorem norm_two_ring : ‖(2 : R)‖ = 2 := by
  have h : 2 = (2 : ℝ) • (1 : R) := by norm_num [Algebra.smul_def, map_ofNat]
  simp_all

theorem matrixChebyshevT_norm_volterra (x y : R)
    (hx : ∀ n, ‖matrixChebyshevT x n‖ ≤ 1) (δ) (hδ : 0 ≤ δ)
    (hd : ‖y - x‖ ≤ δ) (n) :
    ‖matrixChebyshevT y n‖ ≤ 1 + 2 * δ *
      ∑ j ∈ Finset.range n, (n - j : ℕ) * ‖matrixChebyshevT y j‖ := by
  have hterm j (hj : j ∈ Finset.range n) :
      ‖matrixChebyshevU x (n - 1 - j) * chebyshevForcing x y j‖ ≤
        2 * δ * ((n - j : ℕ) * ‖matrixChebyshevT y j‖) := by
    have hjn := Finset.mem_range.mp hj
    have hi : n - 1 - j = ((n - 1 - j : ℕ) : ℤ) := by omega
    have hn : (n - 1 - j : ℕ) + 1 = ((n - j : ℕ) : ℝ) := by
      exact_mod_cast by omega
    rw [hi]
    have matrixChebyshevU_norm_le (n : ℕ) : ‖matrixChebyshevU x n‖ ≤ n + 1 := by
      induction n using Nat.twoStepInduction with
      | zero => simp [matrixChebyshevU]
      | one =>
        have hx1 := by simpa [matrixChebyshevT] using hx 1
        simp [matrixChebyshevU, map_ofNat]
        calc
          _ ≤ _ := norm_mul_le _ _
          _ ≤ 2 := by rw [norm_two_ring]; linarith
          _ = _ := by norm_num
      | more n hn hn1 =>
        have he : matrixChebyshevU x (n + 2 : ℕ) =
            2 * matrixChebyshevT x (n + 2) + matrixChebyshevU x n := by
          unfold matrixChebyshevU matrixChebyshevT
          rw [show (n + 2 : ℕ) = (n : ℤ) + 2 by omega, Chebyshev.U_eq_two_mul_T_add_U]
          simp [map_ofNat]
        rw [he]
        calc
          _ ≤ _ := norm_add_le _ _
          _ ≤ _ := add_le_add (by simpa [norm_two_ring] using norm_mul_le (2 : R) _) hn
          _ ≤ _ := by grind
    calc
      _ ≤ _ := norm_mul_le _ _
      _ ≤ _ :=
        mul_le_mul (matrixChebyshevU_norm_le _) ((by
          unfold chebyshevForcing
          split_ifs with hj
          · subst j
            simpa [matrixChebyshevT] using by linarith
          · calc
              _ ≤ _ := norm_mul_le _ _
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                exact (norm_mul_le _ _).trans (by rw [norm_two_ring]; gcongr) : ‖chebyshevForcing x y j‖ ≤ 2 * δ * ‖matrixChebyshevT y j‖))
          (norm_nonneg _) (by positivity)
      _ = _ := by grind
  have he : matrixChebyshevT y n = matrixChebyshevT x n +
      chebyshevResponse x (chebyshevForcing x y) n := by
    grind [matrixChebyshevT_perturbation_identity]
  rw [he]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ :=
      add_le_add (hx n) (norm_sum_le _ _)
    _ ≤ _ :=
      add_le_add (le_refl 1) (Finset.sum_le_sum hterm)
    _ = _ := by rw [Finset.mul_sum]

end ChebyshevNorm

section PowerSeriesBounds
variable {R I : Type*} [NormedCommRing R] [NormOneClass R] [DecidableEq I]

/-- Finite Cauchy products preserve a common geometric envelope in any normed
commutative ring, including the complexified matrix entries. -/
theorem powerSeries_prod_geometric_bound (s) (f : I → PowerSeries R)
    (q B) (hq : 0 < q) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ∀ k, ‖PowerSeries.coeff k (f i)‖ ≤ B * q ^ k) (k) :
    ‖PowerSeries.coeff k (∏ i ∈ s, f i)‖ ≤
      B ^ s.card * (k + 1 : ℕ) ^ s.card * q ^ k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp
    split_ifs with hk
    · simp_all
    · simp ; positivity
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm]
    have hh := RoughRegime.SeriesBounds.convolution_coefficient_bound
      (fun j => PowerSeries.coeff j (∏ i ∈ s, f i))
      (fun j => PowerSeries.coeff j (f a)) s.card k q (B ^ s.card) B hq
      (by positivity) hB
      (by grind)
      (by grind)
    rw [PowerSeries.coeff_mul]
    grind [RoughRegime.SeriesBounds.convolution]

end PowerSeriesBounds

section ComplexMatrices
open scoped Matrix.Norms.L2Operator
open RoughRegime.Upper RoughRegime.MatrixUpper RoughRegime.MatrixDeterminant
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def normalizeMatrix (lo hi) (A : Matrix n n ℂ) :=
  (intervalHalfWidth lo hi)⁻¹ • (A - intervalCenter lo hi • 1)

theorem normalizedChebyshev_aeval_complex (lo hi) (A : Matrix n n ℂ) (k) :
    aeval A (normalizedChebyshev lo hi k) = matrixChebyshevT (normalizeMatrix lo hi A) k := by
  rw [normalizedChebyshev, aeval_comp]
  congr 1
  simp [normalizeMatrix, Algebra.smul_def]

theorem normalizedChebyshev_complex_center_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hSpec : spectrum ℝ A ⊆ Set.Icc lo hi) (k) :
    ‖matrixChebyshevT (normalizeMatrix lo hi A) k‖ ≤ 1 := by
  rw [← normalizedChebyshev_aeval_complex]
  rw [← cfc_polynomial _ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
  apply norm_cfc_le (by norm_num)
  intro x hx
  rw [normalizedChebyshev_eval]
  exact RoughRegime.Upper.chebyshev_abs_le_one _
    (interval_argument_mem lo hi x hlo hlt (hSpec hx)) k

theorem matrix_entry_norm_le_l2 (A : Matrix n n ℂ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hi := PiLp.norm_apply_le (T e) i
  have hentry : T e i = A i j := by
    simp [T, e]
  rw [hentry] at hi
  exact hi.trans (by simpa [he, T, Matrix.l2_opNorm_toEuclideanCLM] using
    (T.le_opNorm e))

/-- The complex kernel is evaluated at arbitrary, possibly nonnormal matrices. -/
def complexKernelSeries (lo hi : ℝ) (A : Matrix n n ℂ) : Matrix n n (PowerSeries ℂ) :=
  fun i j => PowerSeries.mk fun k => aeval A (kernelCoefficientPolynomial lo hi k) i j

theorem complex_kernel_coefficient_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hSpec : spectrum ℝ A ⊆ Set.Icc lo hi)
    (η δ) (hη : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ * perturbationConstant η ≤ 1)
    (hd : ‖normalizeMatrix lo hi B - normalizeMatrix lo hi A‖ ≤ δ) (k) :
    ‖aeval B (kernelCoefficientPolynomial lo hi k)‖ ≤
      4 * (intervalRho lo hi / η) ^ k := by
  have hb := recurrence_exponential_majorant _ η δ hη hη1 hδ hsmall
      (matrixChebyshevT_norm_volterra (normalizeMatrix lo hi A) (normalizeMatrix lo hi B) (by grind [normalizedChebyshev_complex_center_bound]) δ hδ hd) k
  unfold kernelCoefficientPolynomial
  rw [map_mul, aeval_C, ← Algebra.smul_def, norm_smul, normalizedChebyshev_aeval_complex]
  have hr := intervalRho_pos lo hi hlo hlt
  split_ifs with hk
  · subst k
    simp [matrixChebyshevT]
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hr, div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hη k)).mpr
    calc
      _ = 2 * intervalRho lo hi ^ k * (η ^ k * ‖matrixChebyshevT _ k‖) := by ring
      _ ≤ 2 * intervalRho lo hi ^ k * 2 := by gcongr
      _ = _ := by ring

/-- A finite combined-index inverse/determinant truncation admits a common
degree-independent bound whenever its entries share a geometric envelope. -/
theorem combined_truncation_uniform_bound (K L : Matrix n n (PowerSeries ℂ))
    (q B) (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hK : ∀ i j k, ‖PowerSeries.coeff k (K i j)‖ ≤ B * q ^ k)
    (hL : ∀ i j k, ‖PowerSeries.coeff k (L i j)‖ ≤ B * q ^ k)
    (i j m) :
    ‖∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (K i j * L.det)‖ ≤
      Fintype.card (Equiv.Perm n) * B ^ (Fintype.card n + 1) *
        ∑' k : ℕ, (k + 1 : ℕ) ^ (Fintype.card n + 1) * q ^ k := by
  let A := Fintype.card (Equiv.Perm n) * B ^ (Fintype.card n + 1)
  have hcoeff k : ‖PowerSeries.coeff k (K i j * L.det)‖ ≤
      A * (k + 1 : ℕ) ^ (Fintype.card n + 1) * q ^ k := by
    rw [mul_comm, PowerSeries.coeff_mul]
    have determinant_series_coefficient_bound (k) : ‖PowerSeries.coeff k L.det‖ ≤
      Fintype.card (Equiv.Perm n) * B ^ Fintype.card n *
        (k + 1 : ℕ) ^ Fintype.card n * q ^ k := by
      rw [Matrix.det_apply, map_sum]
      calc
        _ ≤ _ :=
          norm_sum_le _ _
        _ = ∑ σ : Equiv.Perm n, ‖PowerSeries.coeff k (∏ i, L (σ i) i)‖ := by
          simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro σ hσ
          exact powerSeries_prod_geometric_bound Finset.univ _ q B hq hB
            (by grind) k
        _ = _ := by simp [mul_assoc]
    simpa [RoughRegime.SeriesBounds.convolution, A, pow_succ, mul_assoc] using RoughRegime.SeriesBounds.convolution_coefficient_bound
      _ (fun k => PowerSeries.coeff k (K i j))
      _ k q _ B
      hq (by positivity) hB (determinant_series_coefficient_bound) (by grind)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range _, A * (k + 1) ^ (Fintype.card n + 1) * q ^ k :=
      Finset.sum_le_sum (by grind)
    _ ≤ ∑' k : ℕ, A * ((k + 1 : ℕ) ^ (Fintype.card n + 1) * q ^ k) := by
      simpa [mul_assoc] using ((RoughRegime.SeriesBounds.weighted_geometric_summable (Fintype.card n + 1) q hq hq1).mul_left A).sum_le_tsum _ fun k hk => by positivity
    _ = _ := by rw [tsum_mul_left]

theorem variableKernelSeries_eval_complex (lo hi A) :
    (PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom fun ij => A ij.1 ij.2)).mapMatrix
      (variableKernelSeries lo hi (n := n)) = complexKernelSeries lo hi A := by
  ext i j k
  simp [variableKernelSeries, complexKernelSeries, (by
    rw [Polynomial.aeval_eq_sum_range]
    unfold matrixEntryPolynomial
    have variableMatrix_power_eval_complex (k') : MvPolynomial.eval₂ Complex.ofRealHom (fun ij => A ij.1 ij.2)
      ((variableMatrix n ^ k') i j) = (A ^ k') i j := by
      induction k' generalizing i j with
      | zero => simp [Matrix.one_apply]; split_ifs <;> simp
      | succ k' ih =>
        simp [pow_succ, Matrix.mul_apply, ih]
        simp [variableMatrix]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      variableMatrix_power_eval_complex, Matrix.sum_apply, Matrix.smul_apply]
    rfl : MvPolynomial.eval₂ Complex.ofRealHom (fun ij => A ij.1 ij.2)
    (matrixEntryPolynomial (kernelCoefficientPolynomial lo hi k) i j) = aeval A (kernelCoefficientPolynomial lo hi k) i j)]

/-- Complexification of real matrices preserves the real functional calculus. -/
def ofRealMatrixStarAlgHom : Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' := by
      simp
    map_star' := by
      intro A
      ext i j
      simp }

theorem complexify_matrix_spectrum (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    spectrum ℝ (A.map Complex.ofReal) = spectrum ℝ A := (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).map_spectrum_real (ofRealMatrixStarAlgHom)
    (by
      intro A B h
      ext i j
      exact Complex.ofReal_injective (congrArg (fun M => M i j) h))
    (ofRealMatrixStarAlgHom).toAlgHom.toLinearMap.continuous_of_finiteDimensional

end ComplexMatrices

section ComplexFreeCoordinates
open scoped Matrix.Norms.L2Operator
open RoughRegime.Upper RoughRegime.CombinedPolynomial RoughRegime.MatrixDeterminant
variable (r : ℕ) [NeZero r]

def complexParentValuation (A C : Matrix (Fin r) (Fin r) ℂ) : parentInverseVariables r → ℂ
  | Sum.inl ij => A ij.1 ij.2
  | Sum.inr ⟨_, ij⟩ => C ij.1 ij.2

theorem eval_renamed_series_complex {V W : Type*} (f : V → W) (values P) :
    PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom values)
      (PowerSeries.map (MvPolynomial.rename f).toRingHom P) =
      PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (values ∘ f)) P := by
  ext k
  simpa using MvPolynomial.eval₂_rename _ _ _ _

theorem parentInverseEntryPolynomial_eval_complex (lo hi A C i j m) :
    MvPolynomial.eval₂ Complex.ofRealHom (complexParentValuation r A C)
      (parentInverseEntryPolynomial lo hi r m i j) =
      (intervalGeometricMean lo hi ^ (r + 1))⁻¹ *
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k (complexKernelSeries lo hi A i j * (complexKernelSeries lo hi C).det) := by
  have he : PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (complexParentValuation r A C))
      (combinedVariableSeries r _ lo hi i j) =
      complexKernelSeries lo hi A i j * (complexKernelSeries lo hi C).det := by
    simp [combinedVariableSeries, (by
      rw [inverseVariableSeries, eval_renamed_series_complex]
      exact congrArg (fun K => K i j) (variableKernelSeries_eval_complex lo hi A) : PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (complexParentValuation r A C))
      (inverseVariableSeries r _ lo hi i j) = complexKernelSeries lo hi A i j), (by
        rw [determinantVariableSeries, eval_renamed_series_complex]
        change PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom fun ij : Fin r × Fin r => C ij.1 ij.2)
          _ = _
        rw [RingHom.map_det, variableKernelSeries_eval_complex] : PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (complexParentValuation r A C))
        (determinantVariableSeries r _ lo hi 0) =
        (complexKernelSeries lo hi C).det)]
  simp only [parentInverseEntryPolynomial, truncationEntryPolynomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum, combinedCoefficientPolynomial]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hc := congrArg (PowerSeries.coeff k) he
  simpa using hc

end ComplexFreeCoordinates

section PolynomialBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A concrete finite coefficient envelope for a real polynomial on a complex coordinate ball. -/
def polynomialCoordinateBound (P : MvPolynomial V ℝ) (R) :=
  ∑ α ∈ P.support, ‖P.coeff α‖ * ∏ j : V, R ^ α j

theorem polynomialCoordinateBound_nonneg (P : MvPolynomial V ℝ) (R) (hR : 0 ≤ R) :
    0 ≤ polynomialCoordinateBound P R := by
  unfold polynomialCoordinateBound
  positivity

theorem polynomial_complex_coordinate_bound (P) (z : V → ℂ)
    (R) (hR : 0 ≤ R) (hz : ∀ j, ‖z j‖ ≤ R) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z P‖ ≤ polynomialCoordinateBound P R := by
  rw [MvPolynomial.eval₂_eq']
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro α hα
      rw [norm_mul, norm_prod]
      change ‖(P.coeff α : ℂ)‖ * ∏ j : V, ‖z j ^ α j‖ ≤ _
      rw [Complex.norm_real]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ fun j hj => norm_nonneg _
      intro j hj
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hz j) _

end PolynomialBounds

section CoordinateOperators
open scoped Matrix.Norms.L2Operator
variable (r : ℕ) [NeZero r]

def currentCoordinateMatrix : (incrementVariables r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun z i j := z (Sum.inl (Sum.inl (i, j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def parentCoordinateMatrix : (incrementVariables r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun z i j := z (Sum.inl (Sum.inr ⟨0, (i, j)⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def currentCoordinateCLM : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  (currentCoordinateMatrix r).toContinuousLinearMap

def parentCoordinateCLM : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  (parentCoordinateMatrix r).toContinuousLinearMap

@[simp] theorem currentCoordinateCLM_apply (z i j) :
    currentCoordinateCLM r z i j = z (Sum.inl (Sum.inl (i, j))) := rfl

@[simp] theorem parentCoordinateCLM_apply (z i j) :
    parentCoordinateCLM r z i j = z (Sum.inl (Sum.inr ⟨0, (i, j)⟩)) := rfl

open RoughRegime.Upper

end CoordinateOperators

section UniformNeighborhood
open scoped Matrix.Norms.L2Operator
open RoughRegime.Upper
variable (r : ℕ) [NeZero r]

end UniformNeighborhood

section ActualDerivatives
open scoped Matrix.Norms.L2Operator
open RoughRegime.Upper RoughRegime.ComplexDerivativeBridge
variable (r : ℕ) [NeZero r]

/-- The paper's free moment polynomial after the canonical finite coordinate enumeration. -/
def incrementFinPolynomial (lo hi T y m i) :=
  MvPolynomial.rename (Fintype.equivFin _)
    (incrementEntryPolynomial r lo hi T y m i)

def currentRealCoordinateMatrix (u : incrementVariables r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => u (Sum.inl (Sum.inl (i, j)))

def parentRealCoordinateMatrix (u : incrementVariables r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => u (Sum.inl (Sum.inr ⟨0, (i, j)⟩))

end ActualDerivatives
end

end NearlyMinimax
