module

public import NearlyMinimax.FieldLiftCovariance
public import NearlyMinimax.PopulationRowDerivatives

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! Exact changes of variables for the actual regular-grid cells. -/

open Matrix

variable {d ℓ : ℕ} {j k : ℕ} (hk : 0 < k) (x : Covariate d) (c : Fin d → Fin k)
  (f : Covariate d → ℝ) (w : Covariate d)

def gridAffine : Covariate d :=
  regularGridCorner k c + (k : ℝ)⁻¹ • w

def gridClosedBox : Set (Covariate d) :=
  Icc (regularGridCorner k c) (regularGridCorner k c + fun _ => (k : ℝ)⁻¹)

def gridAffineEquiv :
    Covariate d ≃ᵐ Covariate d :=
  ((Homeomorph.smul (Units.mk0 ((k : ℝ)⁻¹) (by positivity))).trans
    (Homeomorph.addLeft (regularGridCorner k c))).toMeasurableEquiv

include hk

@[simp] theorem gridAffineEquiv_apply : gridAffineEquiv hk c w = gridAffine c w := rfl

variable {c}

theorem gridAffine_preimage_box :
    gridAffine c ⁻¹' gridClosedBox c = unitCube d := by
  have hkr : 0 < (k : ℝ) := by positivity
  ext w
  change ((∀ i, regularGridCorner k c i ≤ regularGridCorner k c i + (k : ℝ)⁻¹ * w i) ∧
    (∀ i, regularGridCorner k c i + (k : ℝ)⁻¹ * w i ≤ regularGridCorner k c i + (k : ℝ)⁻¹)) ↔
    ∀ i, 0 ≤ w i ∧ w i ≤ 1
  constructor
  · intro hw i
    constructor
    · exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hkr)).mp (by grind)
    · apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr hkr)).mp
      grind
  · intro hw
    simp [*]

theorem gridClosedBox_subset_cube : gridClosedBox c ⊆ unitCube d := by
  intro z hz i
  refine ⟨(regular_grid_corner_mem_cube hk c i).1.trans (hz.1 i), ?_⟩
  apply (hz.2 i).trans
  change (c i : ℝ) / k + (k : ℝ)⁻¹ ≤ 1
  have hc : ((c i).val : ℝ) + 1 ≤ k := by exact_mod_cast (c i).isLt
  have he : (c i : ℝ) / k + (k : ℝ)⁻¹ = ((c i : ℝ) + 1) / k := by ring
  rw [he]
  bound

/-- The Jacobian is the exact number of regular-grid cells. -/
theorem gridAffine_map_cubeVolume :
    (cubeVolume d).map (gridAffine c) =
      ENNReal.ofReal ((k : ℝ) ^ d) • volume.restrict (gridClosedBox c) := by
  let e := gridAffineEquiv hk c
  have hpre : e ⁻¹' gridClosedBox c = unitCube d := gridAffine_preimage_box hk
  have h := e.restrict_map (volume : Measure (Covariate d)) (gridClosedBox c)
  rw [hpre] at h
  change ((volume.restrict (unitCube d)).map e) = _
  rw [← h]
  change ((volume : Measure (Covariate d)).map (gridAffine c)).restrict _ = _
  have gridAffine_map_volume :
      (volume : Measure (Covariate d)).map (gridAffine c) =
        ENNReal.ofReal ((k : ℝ) ^ d) • volume := by
    have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
    rw [show gridAffine c = (fun z => regularGridCorner k c + z) ∘
      (fun w => (k : ℝ)⁻¹ • w) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume (inv_ne_zero hkr.ne'),
      Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
    simp
  rw [gridAffine_map_volume, Measure.restrict_smul]

theorem gridAffine_ae_pullback
    {P : Covariate d → Prop} (hP : ∀ᵐ z ∂cubeVolume d, P z) :
    ∀ᵐ w ∂cubeVolume d, P (gridAffine c w) := by
  apply ae_of_ae_map (gridAffineEquiv hk c).measurable.aemeasurable
  change ∀ᵐ z ∂(cubeVolume d).map (gridAffine c), P z
  rw [gridAffine_map_cubeVolume hk]
  exact Measure.ae_smul_measure
    (ae_restrict_of_ae_restrict_of_subset (gridClosedBox_subset_cube hk) hP) _

def gridNormalizedAnchor : Covariate d :=
  fun i => (k : ℝ) * (x i - regularGridCorner k (regularGridCell hk x) i)

variable {hk x}

theorem gridNormalizedAnchor_mem_cube
    (hx : x ∈ unitCube d) : gridNormalizedAnchor hk x ∈ unitCube d := by
  have hkr : 0 < (k : ℝ) := by positivity
  intro i
  constructor
  · exact mul_nonneg hkr.le (sub_nonneg.mpr (regular_grid_cell_corner_le hk hx i))
  · change (k : ℝ) * (x i - regularGridCorner k (regularGridCell hk x) i) ≤ 1
    exact (mul_le_mul_of_nonneg_left (abs_le.mp (regular_grid_cell_radius hk hx i)).2 hkr.le).trans_eq (by field_simp)

omit hk in
theorem dyadicAnchoredFeature_affine
    (γ : AnchoredIndex d ℓ) :
    dyadicAnchoredFeature j x
      (gridAffine (k := (2 : ℕ) ^ j) (regularGridCell (by positivity) x) w) γ =
      anchoredFeature (gridNormalizedAnchor (k := (2 : ℕ) ^ j) (by positivity) x) w γ := by
  unfold dyadicAnchoredFeature anchoredFeature
  congr 1
  funext i
  simp only [gridAffine, gridNormalizedAnchor, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- Grid fibers and closed affine boxes differ only on coordinate faces. -/
theorem regular_grid_fiber_ae_box :
    ((regularGridCell hk) ⁻¹' {c} ∩ unitCube d) =ᵐ[volume] gridClosedBox c := by
  have hfaces : ∀ᵐ z : Covariate d ∂volume,
      ∀ i, z i ≠ regularGridCorner k c i + (k : ℝ)⁻¹ := by
    rw [ae_all_iff]
    intro i
    apply ae_iff.mpr
    simp only [not_not]
    change (volume : Measure (Covariate d))
      ((fun z : Covariate d => z i) ⁻¹' {regularGridCorner k c i + (k : ℝ)⁻¹}) = 0
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ : Fin d => (volume : Measure ℝ)) (measure_singleton _)
  filter_upwards [hfaces] with z hz
  apply propext
  constructor
  · intro hzcell
    have hc : regularGridCell hk z = c := hzcell.1
    constructor <;> intro i
    · simpa only [hc] using regular_grid_cell_corner_le hk hzcell.2 i
    · have h := (abs_le.mp (regular_grid_cell_radius hk hzcell.2 i)).2
      simp only [hc] at h
      change z i ≤ regularGridCorner k c i + (k : ℝ)⁻¹
      grind
  · intro hzbox
    refine ⟨?_, gridClosedBox_subset_cube hk hzbox⟩
    change regularGridCell hk z = c
    funext i
    have regular_grid_index_eq_of_box
        (hhi : (z i) < ((c i) : ℝ) / k + (k : ℝ)⁻¹) : regularGridIndex k hk (z i) = (c i) := by
      let c := c i
      have hlo := hzbox.1 i
      have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
      have hf : ⌊(k : ℝ) * (z i)⌋₊ = c.val := by
        apply (Nat.floor_eq_iff (mul_nonneg hkr.le ((div_nonneg (Nat.cast_nonneg _) hkr.le).trans hlo))).2
        constructor
        · have h := (div_le_iff₀ hkr).mp hlo
          nlinarith
        · have h := mul_lt_mul_of_pos_left hhi hkr
          have he : (k : ℝ) * ((c : ℝ) / k + (k : ℝ)⁻¹) = (c : ℝ) + 1 := by field_simp
          rwa [he] at h
      apply Fin.ext
      change min ⌊(k : ℝ) * (z i)⌋₊ (k - 1) = c.val
      omega
    apply regular_grid_index_eq_of_box
    exact lt_of_le_of_ne (hzbox.2 i) (hz i)

theorem regular_grid_fiber_restrict :
    (cubeVolume d).restrict ((regularGridCell hk) ⁻¹' {c}) =
      volume.restrict (gridClosedBox c) := by
  rw [cubeVolume, Measure.restrict_restrict
    ((measurableSet_singleton c).preimage (regular_grid_cell_measurable hk))]
  exact Measure.restrict_congr_set (regular_grid_fiber_ae_box)

variable (k c)

/-- The original cell integral, with the exact Jacobian and boundary convention. -/
theorem regular_grid_cell_integral :
    (k : ℝ) ^ d * (∫ z in (regularGridCell hk) ⁻¹' {c}, f z ∂cubeVolume d) =
      ∫ w, f (gridAffine c w) ∂cubeVolume d := by
  rw [regular_grid_fiber_restrict]
  have gridAffine_integral :
      (∫ w, f (gridAffine c w) ∂cubeVolume d) =
        (k : ℝ) ^ d * ∫ z in gridClosedBox c, f z := by
    have h := integral_map_equiv (μ := cubeVolume d) (gridAffineEquiv hk c) f
    simp only [gridAffineEquiv_apply] at h
    rw [← h]
    change (∫ z, f z ∂(cubeVolume d).map (gridAffine c)) = _
    rw [gridAffine_map_cubeVolume hk, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    rfl
  exact gridAffine_integral.symm
end

section
/-! Original-law dyadic Grams and their exact normalized whitening charts. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

section
variable {d : ℕ} {C : ModelConstants d} {ℓ : ℕ} (θ : RegressionParameter d) (j : ℕ)
  (x : Covariate d)

def dyadicNormalizedAnchor : Covariate d :=
  gridNormalizedAnchor (k := (2 : ℕ) ^ j) (by positivity) x

def dyadicCellAffine (w : Covariate d) : Covariate d :=
  gridAffine (k := (2 : ℕ) ^ j) (regularGridCell (by positivity) x) w

def dyadicNormalizedDensity : Covariate d → ℝ := θ.density ∘ dyadicCellAffine j x

def dyadicKnownGram :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ := fun γ δ =>
  dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂cubeVolume d

def dyadicPopulationGram :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ := fun γ δ =>
  dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂designLaw θ

def dyadicPreconditionedGram : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  (dyadicKnownGram j x)⁻¹ * dyadicPopulationGram θ j x

theorem admissible_designLaw_setIntegral
    (hθ : Admissible C θ)
    {s : Set (Covariate d)} (hs : MeasurableSet s) (f : Covariate d → ℝ) :
    (∫ z in s, f z ∂designLaw θ) = ∫ z in s, θ.density z * f z ∂cubeVolume d := by
  unfold designLaw
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (hθ.1.ennreal_ofReal.aemeasurable) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hθ.2.2.1] with z hz
  rw [ENNReal.toReal_ofReal (C.densityLower_pos.le.trans hz.1)]
  rfl

end

variable {d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) {j : ℕ} {x : Covariate d}

theorem dyadicKnownGram_eq_normalized :
    dyadicKnownGram (ℓ := ℓ) j x = anchoredGram (dyadicNormalizedAnchor j x) := by
  ext γ δ
  simpa only [Nat.cast_pow, Nat.cast_ofNat, dyadicKnownGram, dyadicPilotScale,
    dyadicPilotCell, Set.preimage, Set.mem_singleton_iff, dyadicAnchoredFeature_affine,
    anchoredGram, dyadicNormalizedAnchor] using regular_grid_cell_integral ((2 : ℕ) ^ j)
        (regularGridCell (by positivity) x)
        (fun z => dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ)

include hθ

theorem dyadicPopulationGram_eq_normalized :
    dyadicPopulationGram (ℓ := ℓ) θ j x =
      anchoredDensityGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x) := by
  ext γ δ
  change dyadicPilotScale d j * (∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂designLaw θ) = _
  rw [admissible_designLaw_setIntegral θ hθ (dyadicPilotCell_measurable j x)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, dyadicPilotScale, dyadicPilotCell,
    Set.preimage, Set.mem_singleton_iff, dyadicAnchoredFeature_affine, anchoredDensityGram,
    dyadicNormalizedAnchor, dyadicNormalizedDensity, Function.comp_apply, dyadicCellAffine] using regular_grid_cell_integral ((2 : ℕ) ^ j)
        (regularGridCell (by positivity) x)
        (fun z => θ.density z * (dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ))

theorem dyadicNormalizedDensity_measurable :
    Measurable (dyadicNormalizedDensity θ j x) :=
  hθ.1.comp (gridAffineEquiv (by positivity) _).measurable

variable (x)

theorem dyadicNormalizedDensity_bounds :
    ∀ᵐ w ∂cubeVolume d, C.densityLower ≤ dyadicNormalizedDensity θ j x w ∧
      dyadicNormalizedDensity θ j x w ≤ C.densityUpper :=
  gridAffine_ae_pullback (by positivity) hθ.2.2.1

omit hθ

variable (j)

theorem dyadicKnownGram_posDef :
    (dyadicKnownGram (ℓ := ℓ) j x).PosDef := by
  rw [dyadicKnownGram_eq_normalized]
  exact anchoredGram_posDef _
end

section
/-! Exact original-observation population means of the concrete raw pilot.
The conditional error centering and affine cell map are proved explicitly. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

section
variable {d : ℕ} {C : ModelConstants d} {ℓ : ℕ} (θ : RegressionParameter d) (j : ℕ)
  (x : Covariate d)

def dyadicResponseMoment : AnchoredIndex d ℓ → ℝ :=
  fun γ => dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * θ.regression z ∂designLaw θ

def dyadicConstantMoment : AnchoredIndex d ℓ → ℝ :=
  fun γ => dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ ∂designLaw θ

/-- A measurable function of the observed design integrates under the exact
design marginal. This follows from the actual observation measure's map. -/
theorem observationLaw_integral_design
    (hθ : Admissible C θ) {g : Covariate d → ℝ}
    (hg : Measurable g) : (∫ z, g z.1 ∂observationLaw θ) = ∫ x, g x ∂designLaw θ := by
  have hp := observationLaw_fst_measurePreserving hθ
  rw [← hp.map_eq]
  exact (integral_map hp.aemeasurable hg.aestronglyMeasurable).symm

end

variable {d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) {j : ℕ} {x : Covariate d} (hx : x ∈ unitCube d)
  (γ : AnchoredIndex d ℓ)
include hθ

theorem dyadicPilotPopulation_gram (δ : AnchoredIndex d ℓ) :
    dyadicPilotPopulation θ j x (Sum.inl (γ, δ)) = dyadicPopulationGram θ j x γ δ := by
  unfold dyadicPilotPopulation dyadicPilotFeature
  rw [integral_const_mul]
  change dyadicPilotScale d j * (∫ z, (dyadicPilotCell j x).indicator
      (fun z => dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ) z.1
        ∂observationLaw θ) = dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
          dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂designLaw θ
  have hg : Measurable (fun z => dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ) :=
    (dyadicAnchoredFeature_measurable j x γ).mul (dyadicAnchoredFeature_measurable j x δ)
  rw [observationLaw_integral_design θ hθ
    (hg.indicator (dyadicPilotCell_measurable j x)), integral_indicator (dyadicPilotCell_measurable j x)]

theorem dyadicPilotPopulation_constant :
    dyadicPilotPopulation θ j x (Sum.inr (Sum.inr γ)) = dyadicConstantMoment θ j x γ := by
  unfold dyadicPilotPopulation dyadicPilotFeature
  rw [integral_const_mul]
  change dyadicPilotScale d j * (∫ z, (dyadicPilotCell j x).indicator
      (fun z => dyadicAnchoredFeature j x z γ) z.1 ∂observationLaw θ) = _
  rw [observationLaw_integral_design θ hθ
    ((dyadicAnchoredFeature_measurable j x γ).indicator (dyadicPilotCell_measurable j x)),
    integral_indicator (dyadicPilotCell_measurable j x)]
  rfl

include hx in
/-- The response vector's genuine mean uses the conditional zero mean of the
original errors, even when their conditional laws depend on the design. -/
theorem dyadicPilotPopulation_response :
    dyadicPilotPopulation θ j x (Sum.inr (Sum.inl γ)) = dyadicResponseMoment θ j x γ := by
  let := observationLaw_isProbability C θ hθ
  unfold dyadicPilotPopulation
  rw [observationLaw_integral_conditioning hθ
    ((dyadicPilotFeature_memLp_two C hθ j x hx (Sum.inr (Sum.inl γ))).integrable (by norm_num))]
  have heq : (fun z => ∫ u, dyadicPilotFeature j x (Sum.inr (Sum.inl γ))
      (z, θ.regression z + u) ∂θ.errors z) =ᵐ[designLaw θ]
      (fun z => dyadicPilotScale d j * (dyadicPilotCell j x).indicator
        (fun z => dyadicAnchoredFeature j x z γ * θ.regression z) z) := by
    filter_upwards [hθ.2.2.2.2.2.2.2] with z hz
    by_cases hcell : z ∈ dyadicPilotCell j x
    · have hi : (fun u => dyadicPilotFeature j x (Sum.inr (Sum.inl γ)) (z, θ.regression z + u)) =
          (fun u => dyadicPilotScale d j * ((θ.regression z + u) * dyadicAnchoredFeature j x z γ)) := by
        funext u
        simp [dyadicPilotFeature, dyadicPilotScalar, hcell]
      rw [hi, integral_const_mul, integral_mul_const]
      simp only [indicator_of_mem hcell]
      rw [integral_add (integrable_const _) hz.1, integral_const, hz.2.2.2.1]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, add_zero]
      ring
    · simp [dyadicPilotFeature, hcell]
  rw [integral_congr_ae heq, integral_const_mul, integral_indicator (dyadicPilotCell_measurable j x)]
  rfl

theorem dyadicResponseMoment_eq_normalized :
    dyadicResponseMoment (ℓ := ℓ) θ j x =
      anchoredVectorMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (θ.regression ∘ dyadicCellAffine j x) := by
  funext γ
  unfold dyadicResponseMoment
  rw [admissible_designLaw_setIntegral θ hθ (dyadicPilotCell_measurable j x)]
  have h := @regular_grid_cell_integral _ ((2 : ℕ) ^ j) (by positivity)
    (regularGridCell (by positivity) x)
    (fun z => θ.density z * (dyadicAnchoredFeature j x z γ * θ.regression z))
  change ((((2 : ℕ) ^ j : ℕ) : ℝ)) ^ d * (∫ z in dyadicPilotCell j x,
    θ.density z * (dyadicAnchoredFeature j x z γ * θ.regression z) ∂cubeVolume d) = _ at h
  change dyadicPilotScale d j * (∫ z in dyadicPilotCell j x,
    θ.density z * (dyadicAnchoredFeature j x z γ * θ.regression z) ∂cubeVolume d) = _
  rw [show dyadicPilotScale d j = ((((2 : ℕ) ^ j : ℕ) : ℝ)) ^ d by simp [dyadicPilotScale], h]
  unfold anchoredVectorMoment dyadicNormalizedDensity dyadicCellAffine dyadicNormalizedAnchor
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    dsimp only [Function.comp_apply]
    rw [dyadicAnchoredFeature_affine]
    ring)

theorem dyadicConstantMoment_eq_normalized :
    dyadicConstantMoment (ℓ := ℓ) θ j x =
      anchoredVectorMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x) (fun _ => 1) := by
  funext γ
  unfold dyadicConstantMoment
  rw [admissible_designLaw_setIntegral θ hθ (dyadicPilotCell_measurable j x)]
  have h := @regular_grid_cell_integral _ ((2 : ℕ) ^ j) (by positivity)
    (regularGridCell (by positivity) x) (fun z => θ.density z * dyadicAnchoredFeature j x z γ)
  change ((((2 : ℕ) ^ j : ℕ) : ℝ)) ^ d * (∫ z in dyadicPilotCell j x,
    θ.density z * dyadicAnchoredFeature j x z γ ∂cubeVolume d) = _ at h
  change dyadicPilotScale d j * (∫ z in dyadicPilotCell j x,
    θ.density z * dyadicAnchoredFeature j x z γ ∂cubeVolume d) = _
  rw [show dyadicPilotScale d j = ((((2 : ℕ) ^ j : ℕ) : ℝ)) ^ d by simp [dyadicPilotScale], h]
  unfold anchoredVectorMoment dyadicNormalizedDensity dyadicCellAffine dyadicNormalizedAnchor
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    dsimp only [Function.comp_apply]
    rw [dyadicAnchoredFeature_affine]
    simp)
end

section
/-! Actual known-Gram preconditioning of the dyadic raw features and its
uniform original-law L² budget. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

section
variable {d ℓ : ℕ} {C : ModelConstants d} (θ : RegressionParameter d)
  (hθ : Admissible C θ) (j : ℕ) (x : Covariate d) (hx : x ∈ unitCube d)
  (a : LocalPilotIndex d ℓ)

def localPilotRow : AnchoredIndex d ℓ :=
  match a with
  | Sum.inl (γ, _) => γ
  | Sum.inr (Sum.inl γ) => γ
  | Sum.inr (Sum.inr γ) => γ

def localPilotReplaceRow
    (β : AnchoredIndex d ℓ) : LocalPilotIndex d ℓ :=
  match a with
  | Sum.inl (_, δ) => Sum.inl (β, δ)
  | Sum.inr (Sum.inl _) => Sum.inr (Sum.inl β)
  | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr β)

/-- Precisely `K 1_I (B⁻¹ψψᵀ, B⁻¹ψY, B⁻¹ψ)` from the manuscript. -/
def preconditionedPilotFeature
    (z : Observation d) : ℝ :=
  ∑ β : AnchoredIndex d ℓ, (dyadicKnownGram j x)⁻¹ (localPilotRow a) β *
    dyadicPilotFeature j x (localPilotReplaceRow a β) z

def preconditionedPilotPopulation : ℝ :=
  ∫ z, preconditionedPilotFeature j x a z ∂observationLaw θ

variable {j x}

theorem preconditionedPilotFeature_measurable : Measurable (preconditionedPilotFeature j x a) :=
  Finset.measurable_sum Finset.univ (fun β _ =>
    measurable_const.mul (dyadicPilotFeature_measurable j x _))

include hθ hx

variable {θ}

theorem preconditionedPilotFeature_memLp_two :
    MemLp (preconditionedPilotFeature j x a) 2 (observationLaw θ) :=
  memLp_finsetSum Finset.univ (fun β _ =>
    (dyadicPilotFeature_memLp_two C hθ j x hx (localPilotReplaceRow a β)).const_mul _)

/-- The exact preconditioned means are the known linear transform of the
original-law raw means; no population equivalence is assumed. -/
theorem preconditionedPilotPopulation_eq_sum :
    preconditionedPilotPopulation θ j x a =
      ∑ β : AnchoredIndex d ℓ, (dyadicKnownGram j x)⁻¹ (localPilotRow a) β *
        dyadicPilotPopulation θ j x (localPilotReplaceRow a β) := by
  let := observationLaw_isProbability C θ hθ
  unfold preconditionedPilotPopulation preconditionedPilotFeature
  rw [integral_finsetSum _ (fun β _ =>
    ((dyadicPilotFeature_memLp_two C hθ j x hx _).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, dyadicPilotPopulation]

theorem preconditionedPilotPopulation_gram
    {γ δ : AnchoredIndex d ℓ} :
    preconditionedPilotPopulation θ j x (Sum.inl (γ, δ)) =
      dyadicPreconditionedGram θ j x γ δ := by
  rw [preconditionedPilotPopulation_eq_sum hθ hx]
  simp only [localPilotRow, localPilotReplaceRow, dyadicPilotPopulation_gram hθ,
    dyadicPreconditionedGram, Matrix.mul_apply]

theorem preconditionedPilotPopulation_response
    {γ : AnchoredIndex d ℓ} :
    preconditionedPilotPopulation θ j x (Sum.inr (Sum.inl γ)) =
      anchoredPreconditionedMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (θ.regression ∘ dyadicCellAffine j x) γ := by
  rw [preconditionedPilotPopulation_eq_sum hθ hx]
  simp only [localPilotRow, localPilotReplaceRow, dyadicPilotPopulation_response hθ hx,
    dyadicKnownGram_eq_normalized, anchoredPreconditionedMoment, Matrix.mulVec, dotProduct,
    dyadicResponseMoment_eq_normalized hθ]

theorem preconditionedPilotPopulation_constant
    {γ : AnchoredIndex d ℓ} :
    preconditionedPilotPopulation θ j x (Sum.inr (Sum.inr γ)) =
      anchoredPreconditionedMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (fun _ => 1) γ := by
  rw [preconditionedPilotPopulation_eq_sum hθ hx]
  simp only [localPilotRow, localPilotReplaceRow, dyadicPilotPopulation_constant hθ,
    dyadicKnownGram_eq_normalized, anchoredPreconditionedMoment, Matrix.mulVec, dotProduct,
    dyadicConstantMoment_eq_normalized hθ]

omit hθ hx in
theorem dyadicKnownGram_inverse_uniform_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ, ∀ x ∈ unitCube d, ‖(dyadicKnownGram (ℓ := ℓ) j x)⁻¹‖ ≤ L := by
  obtain ⟨L, hL, hbound⟩ := anchoredGram_inverse_uniform_bound (d := d) (ℓ := ℓ)
  refine ⟨L, hL, ?_⟩
  intro j x hx
  rw [dyadicKnownGram_eq_normalized]
  exact hbound _ (gridNormalizedAnchor_mem_cube hx)

end

section
variable (d ℓ : ℕ)

/-- One fixed inverse-Gram bound is selected once for the feature geometry. -/
def pilotInverseBound : ℝ :=
  Classical.choose (dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ))

theorem pilotInverseBound_pos : 0 < pilotInverseBound d ℓ :=
  (Classical.choose_spec (dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ))).1

end

variable {d : ℕ} (C : ModelConstants d) {ℓ : ℕ}

theorem pilotInverseBound_le {j : ℕ} {x : Covariate d} (hx : x ∈ unitCube d) :
    ‖(dyadicKnownGram (ℓ := ℓ) j x)⁻¹‖ ≤ pilotInverseBound d ℓ :=
  (Classical.choose_spec (dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ))).2 j x hx

def preconditionedPilotMomentConstant (ℓ : ℕ) : ℝ :=
  max 1 ((Fintype.card (AnchoredIndex d ℓ) : ℝ) ^ 2 * pilotInverseBound d ℓ ^ 2 *
    dyadicPilotMomentConstant C)

theorem preconditionedPilotMomentConstant_pos (ℓ : ℕ) :
    0 < preconditionedPilotMomentConstant C ℓ := zero_lt_one.trans_le (le_max_left _ _)

/-- A single fixed-model constant bounds every actual preconditioned raw
coordinate, uniformly in dyadic level and anchor. -/
theorem preconditionedPilotFeature_uniform_second_le {C : ModelConstants d}
    {θ : RegressionParameter d} (hθ : Admissible C θ) (j : ℕ) {x : Covariate d}
    (hx : x ∈ unitCube d) {a : LocalPilotIndex d ℓ} :
    (∫ z, preconditionedPilotFeature j x a z ^ 2 ∂observationLaw θ) ≤
      preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
  let L := pilotInverseBound d ℓ
  have preconditionedPilotFeature_second_le :
      (∫ z, preconditionedPilotFeature j x a z ^ 2 ∂observationLaw θ) ≤
        (Fintype.card (AnchoredIndex d ℓ) : ℝ) ^ 2 * L ^ 2 *
          dyadicPilotMomentConstant C * dyadicPilotScale d j := by
    letI : Nonempty (AnchoredIndex d ℓ) := ⟨localPilotRow a⟩
    let B := (dyadicKnownGram (ℓ := ℓ) j x)⁻¹
    let f (β : AnchoredIndex d ℓ) (z : Observation d) := B (localPilotRow a) β *
      dyadicPilotFeature j x (localPilotReplaceRow a β) z
    have hlp (β : AnchoredIndex d ℓ) : MemLp (f β) 2 (observationLaw θ) :=
      (dyadicPilotFeature_memLp_two C hθ j x hx _).const_mul _
    have hfirst : (∫ z, preconditionedPilotFeature j x a z ^ 2 ∂observationLaw θ) ≤
        (Fintype.card (AnchoredIndex d ℓ) : ℝ) * ∑ β, ∫ z, f β z ^ 2 ∂observationLaw θ := by
      have h := integral_mono (preconditionedPilotFeature_memLp_two hθ hx a).integrable_sq
        ((integrable_finsetSum Finset.univ (fun β _ => (hlp β).integrable_sq)).const_mul _)
        (fun z => by simpa [preconditionedPilotFeature, f, B] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun β => f β z))
      rwa [integral_const_mul, integral_finsetSum _ (fun β _ => (hlp β).integrable_sq)] at h
    have hb (β : AnchoredIndex d ℓ) : |B (localPilotRow a) β| ≤ L := by
      exact Eq.trans_le (Real.norm_eq_abs _).symm <| le_trans (matrix_real_entry_norm_le B (localPilotRow a) β)
        (pilotInverseBound_le hx)
    have hcoord (β : AnchoredIndex d ℓ) : (∫ z, f β z ^ 2 ∂observationLaw θ) ≤
        L ^ 2 * dyadicPilotMomentConstant C * dyadicPilotScale d j := by
      simp only [f, mul_pow, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (dyadicPilotFeature_second_le C hθ j x hx)
        (sq_nonneg _)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right (by
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb β) 2) (mul_nonneg (dyadicPilotMomentConstant_pos C).le (dyadicPilotScale_pos d j).le)])
    apply hfirst.trans
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun β _ => hcoord β))
      (Nat.cast_nonneg _)).trans_eq
    simp [pow_two, mul_assoc]
  apply preconditionedPilotFeature_second_le.trans
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (dyadicPilotScale_pos d j).le
end

/-! Genuine clipped dyadic grid nesting, including the cube's right boundary. -/

theorem regular_grid_same_cell_congr {d k l : ℕ} (h : k = l) (hk : 0 < k) (hl : 0 < l)
    (x z : Covariate d) : (regularGridCell hk z = regularGridCell hk x) ↔
      (regularGridCell hl z = regularGridCell hl x) := by
  subst l
  rfl

section
variable {d : ℕ} (k : ℕ) {hk : 0 < k}

theorem regular_grid_index_parent (x : ℝ) :
    (regularGridIndex (2 * k) (by omega) x).val / 2 = (regularGridIndex k hk x).val := by
  have hre : ((2 * k : ℕ) : ℝ) * x = ((k : ℝ) * x) * (2 : ℕ) := by push_cast; ring
  have hf : ⌊((2 * k : ℕ) : ℝ) * x⌋₊ / 2 = ⌊(k : ℝ) * x⌋₊ := by
    rw [hre, Nat.mul_cast_floor_div_cancel (by decide : (2 : ℕ) ≠ 0)]
  simp only [regularGridIndex, Fin.val_mk]
  omega

/-- A genuine fine-cell equality implies equality of the dyadic parent labels. -/
theorem regular_grid_cell_parent_eq
    {x z : Covariate d}
    (h : regularGridCell (by omega) z = regularGridCell (k := 2 * k) (by omega) x) :
    regularGridCell hk z = regularGridCell hk x := by
  funext i
  apply Fin.ext
  have hi := congrArg (fun c => (c i).val / 2) h
  change (regularGridIndex (2 * k) (by omega) (z i)).val / 2 =
    (regularGridIndex (2 * k) (by omega) (x i)).val / 2 at hi
  rw [regular_grid_index_parent k, regular_grid_index_parent k] at hi
  exact hi

theorem dyadicPilotCell_subset_parent {j : ℕ} {x : Covariate d} :
    dyadicPilotCell j x ⊆ dyadicPilotCell (j - 1) x := by
  cases j with
  | zero => simp
  | succ j =>
    intro z hz
    apply regular_grid_cell_parent_eq ((2 : ℕ) ^ j)
    change regularGridCell (by positivity) z =
      regularGridCell (by positivity) x at hz
    grind

end

section
/-! The exact current/parent free-moment input of the determinant-cleared
increment polynomial, including the virtual identity parent at level zero. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {d ℓ n : ℕ} {C : ModelConstants d} (θ : RegressionParameter d)
  (hθ : Admissible C θ) (j : ℕ) (x : Covariate d) (hx : x ∈ unitCube d) (t : Bool)
  (v : incrementVariables (anchoredDimension d ℓ)) (z : Observation d)
  (i : Fin (anchoredDimension d ℓ))

def anchoredFinIndex : AnchoredIndex d ℓ :=
  (Fintype.equivFin (AnchoredIndex d ℓ)).symm i

def dyadicIncrementFeature : ℝ :=
  match v with
  | Sum.inl m => match m with
    | Sum.inl it =>
      preconditionedPilotFeature j x (Sum.inl (anchoredFinIndex it.1, anchoredFinIndex it.2)) z
    | Sum.inr it =>
      if j = 0 then (if it.2.1 = it.2.2 then 1 else 0) else
        preconditionedPilotFeature (j - 1) x (Sum.inl (anchoredFinIndex it.2.1, anchoredFinIndex it.2.2)) z
  | Sum.inr pri =>
    if pri.1 && (j == 0) then 0 else
      preconditionedPilotFeature (if pri.1 then j - 1 else j) x
        (if pri.2.1 then Sum.inr (Sum.inr (anchoredFinIndex pri.2.2))
          else Sum.inr (Sum.inl (anchoredFinIndex pri.2.2))) z

def dyadicIncrementRawVector :
    Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ :=
  fun a => dyadicIncrementFeature j x
    ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) z

def dyadicIncrementRawMean :
    Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ :=
  fun a => ∫ z, dyadicIncrementRawVector j x z a ∂observationLaw θ

theorem dyadicIncrementFeature_measurable : Measurable (dyadicIncrementFeature j x v) := by
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      rcases v with ⟨i, t⟩
      exact preconditionedPilotFeature_measurable _
    | inr v =>
      change Measurable (fun z : Observation d => if j = 0 then
        (if v.2.1 = v.2.2 then (1 : ℝ) else 0) else
        preconditionedPilotFeature (j - 1) x
          (Sum.inl (anchoredFinIndex v.2.1, anchoredFinIndex v.2.2)) z)
      split_ifs <;> first | fun_prop | exact preconditionedPilotFeature_measurable _
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    change Measurable (fun z : Observation d => if parent && (j == 0) then (0 : ℝ) else
      preconditionedPilotFeature (if parent then j - 1 else j) x
        (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
          else Sum.inr (Sum.inl (anchoredFinIndex i))) z)
    split_ifs <;> first | fun_prop | exact preconditionedPilotFeature_measurable _

theorem dyadicIncrementRawVector_measurable :
    Measurable (dyadicIncrementRawVector (ℓ := ℓ) j x) :=
  measurable_pi_iff.mpr (fun _ => dyadicIncrementFeature_measurable j x _)

include hθ hx

theorem dyadicIncrementFeature_memLp_two :
    MemLp (dyadicIncrementFeature j x v) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      rcases v with ⟨i, t⟩
      exact preconditionedPilotFeature_memLp_two hθ hx _
    | inr v =>
      change MemLp (fun z : Observation d => if j = 0 then
        (if v.2.1 = v.2.2 then (1 : ℝ) else 0) else
        preconditionedPilotFeature (j - 1) x
          (Sum.inl (anchoredFinIndex v.2.1, anchoredFinIndex v.2.2)) z) 2 (observationLaw θ)
      split_ifs <;> first | exact memLp_const _ | exact preconditionedPilotFeature_memLp_two hθ hx _
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    change MemLp (fun z : Observation d => if parent && (j == 0) then (0 : ℝ) else
      preconditionedPilotFeature (if parent then j - 1 else j) x
        (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
          else Sum.inr (Sum.inl (anchoredFinIndex i))) z) 2 (observationLaw θ)
    split_ifs <;> first | simp | exact preconditionedPilotFeature_memLp_two hθ hx _

/-- Original-law moment bound for every current/parent free coordinate;
the level-zero identity parent is covered by the same fixed constant. -/
theorem dyadicIncrementFeature_second_le :
    (∫ z, dyadicIncrementFeature j x v z ^ 2 ∂observationLaw θ) ≤
      preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
  let := observationLaw_isProbability C θ hθ
  have hC := preconditionedPilotMomentConstant_pos C ℓ
  have hroot : 1 ≤ preconditionedPilotMomentConstant C ℓ := le_max_left _ _
  have hnon :=
    mul_nonneg hC.le (dyadicPilotScale_pos d j).le
  have hparent (a : LocalPilotIndex d ℓ) :=
    (preconditionedPilotFeature_uniform_second_le hθ (j - 1) hx (a := a)).trans
      (mul_le_mul_of_nonneg_left (show dyadicPilotScale d (j - 1) ≤ dyadicPilotScale d j by
          unfold dyadicPilotScale
          bound) hC.le)
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      rcases v with ⟨i, t⟩
      exact preconditionedPilotFeature_uniform_second_le hθ j hx
    | inr v =>
      dsimp only [dyadicIncrementFeature]
      split_ifs <;> first
        | simpa using (mul_le_mul hroot (by
            unfold dyadicPilotScale
            bound) (by norm_num : (0 : ℝ) ≤ 1) hC.le)
        | simpa using hnon
        | exact hparent _
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    cases parent with
    | false =>
      cases response
      all_goals first
        | simpa [dyadicIncrementFeature] using preconditionedPilotFeature_uniform_second_le hθ j hx
        | simpa [dyadicIncrementFeature] using preconditionedPilotFeature_uniform_second_le hθ j hx
    | true =>
      cases response <;> by_cases hj : j = 0
      all_goals first
        | simpa [dyadicIncrementFeature, hj] using hnon
        | simpa [dyadicIncrementFeature, hj] using hparent
            (Sum.inr (Sum.inl (anchoredFinIndex i)))
        | simpa [dyadicIncrementFeature, hj] using hparent
            (Sum.inr (Sum.inr (anchoredFinIndex i)))

theorem dyadicIncrementRawVector_second_le :
    (∫ z, ‖dyadicIncrementRawVector (ℓ := ℓ) j x z‖ ^ 2 ∂observationLaw θ) ≤
      Fintype.card (incrementVariables (anchoredDimension d ℓ)) *
        preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
  let := observationLaw_isProbability C θ hθ
  apply (KernelMomentBounds.vector_second_le_sum_coordinates
    (dyadicIncrementRawVector_measurable j x) (fun _ => dyadicIncrementFeature_memLp_two θ hθ j x hx _)).trans
  exact (Finset.sum_le_sum (fun a _ => dyadicIncrementFeature_second_le θ hθ j x hx _)).trans_eq
    (by simp [mul_assoc])

/-- The finite-coordinate current Gram and the two true vector moment families. -/
def dyadicFinPilotGram :
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  anchoredFinReindex d ℓ (dyadicPreconditionedGram θ j x)

def dyadicFinPilotMoments :
    Bool → Fin (anchoredDimension d ℓ) → ℝ :=
  fun response i => preconditionedPilotPopulation θ j x
    (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
      else Sum.inr (Sum.inl (anchoredFinIndex i)))

def dyadicIncrementPopulation :
    incrementVariables (anchoredDimension d ℓ) → ℝ :=
  incrementValuation (dyadicFinPilotGram θ j x)
    (if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) x)
    (dyadicFinPilotMoments θ j x)
    (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x)

variable {θ}

/-- Original observation-law integration produces precisely the free-moment
population point, including the deterministic identity/zero root parent. -/
theorem dyadicIncrementFeature_integral :
    (∫ z, dyadicIncrementFeature j x v z ∂observationLaw θ) =
      dyadicIncrementPopulation θ j x v := by
  let := observationLaw_isProbability C θ hθ
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      rcases v with ⟨i, t⟩
      simpa [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation,
        RoughRegime.CombinedPolynomial.entryValuation, dyadicFinPilotGram,
        anchoredFinReindex, Matrix.reindexAlgEquiv, Matrix.reindex, anchoredFinIndex,
        preconditionedPilotPopulation] using
        preconditionedPilotPopulation_gram hθ hx
    | inr v =>
      by_cases hj : j = 0
      · simp [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation,
          RoughRegime.CombinedPolynomial.entryValuation, hj, Matrix.one_apply]
      · simpa [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation,
          RoughRegime.CombinedPolynomial.entryValuation, dyadicFinPilotGram,
          anchoredFinReindex, Matrix.reindexAlgEquiv, Matrix.reindex, anchoredFinIndex, hj,
          preconditionedPilotPopulation] using
          preconditionedPilotPopulation_gram hθ hx
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    cases parent <;> cases response <;> by_cases hj : j = 0
    all_goals simp [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation,
      dyadicFinPilotMoments, hj, preconditionedPilotPopulation]

theorem dyadicIncrementRawMean_eq_population :
    dyadicIncrementRawMean (ℓ := ℓ) θ j x = fun a =>
      dyadicIncrementPopulation θ j x
        ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) := by
  funext a
  exact dyadicIncrementFeature_integral hθ j x hx _

omit hx in
theorem dyadicFinPilotGram_eq_normalized :
    dyadicFinPilotGram (ℓ := ℓ) θ j x =
      anchoredFinNormalizedGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x) := by
  unfold dyadicFinPilotGram dyadicPreconditionedGram anchoredFinNormalizedGram
  rw [dyadicKnownGram_eq_normalized, dyadicPopulationGram_eq_normalized hθ]

theorem dyadicIncrementRawVector_sample_facts :
    iIndepFun (fun i (z : Fin n → Observation d) => dyadicIncrementRawVector (ℓ := ℓ) j x (z i)) (sampleLaw θ n) ∧
    (∀ i : Fin n, Measurable (fun z : Fin n → Observation d => dyadicIncrementRawVector (ℓ := ℓ) j x (z i))) ∧
    (∀ i t : Fin n, IdentDistrib
      (fun z : Fin n → Observation d => dyadicIncrementRawVector (ℓ := ℓ) j x (z i))
      (fun z : Fin n → Observation d => dyadicIncrementRawVector (ℓ := ℓ) j x (z t)) (sampleLaw θ n) (sampleLaw θ n)) ∧
    (∀ (i : Fin n) a, MemLp (fun z : Fin n → Observation d => dyadicIncrementRawVector (ℓ := ℓ) j x (z i) a)
      2 (sampleLaw θ n)) ∧
    (∀ (i : Fin n) a, (∫ z : Fin n → Observation d, dyadicIncrementRawVector (ℓ := ℓ) j x (z i) a ∂sampleLaw θ n) =
      dyadicIncrementRawMean θ j x a) := by
  let := observationLaw_isProbability C θ hθ
  have hm := dyadicIncrementRawVector_measurable (ℓ := ℓ) j x
  have hp (i : Fin n) : MeasurePreserving (fun z : Fin n → Observation d => z i)
      (sampleLaw θ n) (observationLaw θ) := measurePreserving_eval _ i
  refine ⟨iIndepFun_pi (fun _ : Fin n => hm.aemeasurable),
    fun i => hm.comp (measurable_pi_apply i), ?_, ?_, ?_⟩
  · intro i t
    have ht : IdentDistrib (fun z : Fin n → Observation d => z i)
        (fun z : Fin n → Observation d => z t) (sampleLaw θ n) (sampleLaw θ n) :=
      ⟨(hp i).aemeasurable, (hp t).aemeasurable, (hp i).map_eq.trans (hp t).map_eq.symm⟩
    exact ht.comp hm
  · intro i a
    exact (dyadicIncrementFeature_memLp_two θ hθ j x hx _).comp_measurePreserving (hp i)
  · intro i a
    exact integral_comp_eval (μ := fun _ : Fin n => observationLaw θ) (i := i)
      ((dyadicIncrementFeature_measurable j x
        ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a)).aestronglyMeasurable)

theorem dyadicIncrementRawVector_sample_second_le
    {i : Fin n} :
    (∫ z : Fin n → Observation d, ‖dyadicIncrementRawVector (ℓ := ℓ) j x (z i)‖ ^ 2 ∂sampleLaw θ n) ≤
      Fintype.card (incrementVariables (anchoredDimension d ℓ)) *
        preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
  let := observationLaw_isProbability C θ hθ
  unfold sampleLaw
  rw [integral_comp_eval (μ := fun _ : Fin n => observationLaw θ) (i := i)
    (((dyadicIncrementRawVector_measurable (ℓ := ℓ) j x).norm.pow_const 2).aestronglyMeasurable)]
  exact dyadicIncrementRawVector_second_le θ hθ j x hx
end

end NearlyMinimax
