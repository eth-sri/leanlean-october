module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegration
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Tactic

/-! # The position rescaling used to normalize the ellipticity ratio -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

section
variable (s : ℝ)

/-- Position rescaling as an actual continuous linear equivalence of the product plane. -/
def bellmanPositionEquiv (hs : 0 < s) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun q := (s * q.1, q.2)
  invFun q := (s⁻¹ * q.1, q.2)
  map_add' q z := by ext <;> simp [mul_add]
  map_smul' c q := by ext <;> simp [mul_left_comm]
  left_inv q := by ext <;> simp [hs.ne']
  right_inv q := by ext <;> simp [hs.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Position rescaling preserves the punctured plane. -/
theorem bellmanPositionEquiv_ne_zero hs (q : BellmanPuncturedPlane) :
    bellmanPositionEquiv s hs q.val ≠ (0, 0) := by
  intro h
  apply q.property
  have hx := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change s * q.val.1 = 0 at hx
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hs.ne') hv

/-- The position rescaling is a homeomorphism of the literal punctured carrier. -/
def bellmanPositionHomeomorph (hs : 0 < s) :
    BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun q := ⟨bellmanPositionEquiv s hs q.val, bellmanPositionEquiv_ne_zero s hs q⟩
  invFun q := ⟨bellmanPositionEquiv s⁻¹ (inv_pos.mpr hs) q.val,
    bellmanPositionEquiv_ne_zero s⁻¹ (inv_pos.mpr hs) q⟩
  left_inv q := by
    apply Subtype.ext
    change (s⁻¹ * (s * q.val.1), q.val.2) = q.val
    simp [hs.ne']
  right_inv q := by
    apply Subtype.ext
    change (s * (s⁻¹ * q.val.1), q.val.2) = q.val
    simp [hs.ne']
  continuous_toFun := by
    exact ((bellmanPositionEquiv s hs).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((bellmanPositionEquiv s⁻¹ (inv_pos.mpr hs)).continuous.comp
      continuous_subtype_val).subtype_mk _

end

open MeasureTheory Set

/-! # Radon and homogeneous measure transport under position normalization -/

section
variable {μ : Measure BellmanPuncturedPlane} (hμ : IsBellmanRadon μ)
include hμ

/-- A homeomorphism preserves the literal Radon conditions used for Bellman pairs. -/
theorem IsBellmanRadon.map_homeomorph (T : BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane) :
    IsBellmanRadon (Measure.map T μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  refine ⟨?_, Measure.InnerRegular.map T⟩
  constructor
  intro K hK
  rw [Measure.map_apply T.measurable hK.measurableSet]
  have he : T ⁻¹' K = T.symm '' K := by
    ext q
    constructor
    · intro hq
      exact ⟨T q, hq, T.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      simp [*]
  rw [he]
  exact (hK.image T.symm.continuous).measure_lt_top

/-- Finite scalar multiplication preserves the literal Radon conditions. -/
theorem IsBellmanRadon.smul (c : ENNReal) (hc : c ≠ ⊤) : IsBellmanRadon (c • μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  exact ⟨IsFiniteMeasureOnCompacts.smul μ hc, inferInstance⟩

end

section
variable {β : ℝ} {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
include hμ

/-- Position rescaling preserves every density degree without changing its exponent. -/
theorem HasBellmanDensityDegree.map_position
    s hs :
    HasBellmanDensityDegree β (Measure.map (bellmanPositionHomeomorph s hs) μ) := by
  intro r hr E hE
  let T := bellmanPositionHomeomorph s hs
  let D := bellmanDilationHomeomorph r hr
  have hcomm q : T (D q) = D (T q) := by
    apply Subtype.ext
    change (s * (r ^ 3 * q.val.1), r * q.val.2) =
      (r ^ 3 * (s * q.val.1), r * q.val.2)
    ext <;> ring
  have hset : T ⁻¹' (D '' E) = D '' (T ⁻¹' E) := by
    ext q
    constructor
    · rintro ⟨z, hz, he⟩
      refine ⟨T.symm z, by simpa using hz, ?_⟩
      apply T.injective
      rw [hcomm, T.apply_symm_apply]
      exact he
    · rintro ⟨z, hz, rfl⟩
      grind
  change μ.map T (D '' E) = _
  rw [Measure.map_apply T.measurable (D.measurableEmbedding.measurableSet_image.mpr hE),
    hset, Measure.map_apply T.measurable hE]
  exact hμ r hr (T ⁻¹' E) (T.measurable hE)

/-- Scalar multiplication preserves every density degree. -/
theorem HasBellmanDensityDegree.smul (c : ENNReal) :
    HasBellmanDensityDegree β (c • μ) := by
  intro r hr E hE
  simp [hμ r hr E hE]
  ring

end

/-! # Chain rules and the stationary identity under position rescaling -/

section
variable (s : ℝ) (hs : 0 < s) (φ : ℝ × ℝ → ℝ)

section
variable (hφ : Differentiable ℝ φ)
include hφ

/-- The position derivative acquires exactly the position-rescaling factor. -/
theorem bellmanPositionEquiv_fderiv_position q :
    fderiv ℝ (fun z => φ (bellmanPositionEquiv s hs z)) q (1, 0) =
      s * fderiv ℝ φ (bellmanPositionEquiv s hs q) (1, 0) := by
  let T := bellmanPositionEquiv s hs
  change fderiv ℝ (φ ∘ T) q (1, 0) = _
  rw [((hφ (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have he : T (1, 0) = s • (1, 0) := by
    change (s * 1, (0 : ℝ)) = _
    simp
  change fderiv ℝ φ (T q) (T (1, 0)) = _
  rw [he, map_smul, smul_eq_mul]

/-- Velocity differentiation is unchanged by position rescaling. -/
theorem bellmanPositionEquiv_fderiv_velocity q :
    fderiv ℝ (fun z => φ (bellmanPositionEquiv s hs z)) q (0, 1) =
      fderiv ℝ φ (bellmanPositionEquiv s hs q) (0, 1) := by
  let T := bellmanPositionEquiv s hs
  change fderiv ℝ (φ ∘ T) q (0, 1) = _
  rw [((hφ (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (T q) (s * 0, 1) = _
  simp [mul_zero]
  rfl

end

/-- The second velocity derivative is unchanged by position rescaling. -/
theorem bellmanPositionEquiv_fderiv_velocity_twice (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) q :
    fderiv ℝ (fun z => fderiv ℝ (fun w => φ (bellmanPositionEquiv s hs w)) z (0, 1))
      q (0, 1) =
    fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (bellmanPositionEquiv s hs q) (0, 1) := by
  simp only [bellmanPositionEquiv_fderiv_velocity s hs φ (hφ.differentiable (by simp))]
  exact bellmanPositionEquiv_fderiv_velocity s hs _
    ((bellman_contDiff_direction hφ (0, 1)).differentiable (by simp)) q

end

/-- The adjoint identity is preserved by the literal normalization of both measures. -/
theorem IsBellmanStationaryAdjointPair.map_position {μ η}
    (hp : IsBellmanStationaryAdjointPair μ η) s hs :
    IsBellmanStationaryAdjointPair (Measure.map (bellmanPositionHomeomorph s hs) μ)
      (ENNReal.ofReal s⁻¹ • Measure.map (bellmanPositionHomeomorph s hs) η) := by
  intro φ hφ hc haway
  let T := bellmanPositionEquiv s hs
  let H := bellmanPositionHomeomorph s hs
  have h := hp (fun q => φ (T q)) (hφ.comp T.contDiff) (hc.comp_homeomorph T.toHomeomorph) (by
    intro q hq hzero
    apply haway (tsupport_comp_subset_preimage φ T.continuous hq)
    rw [hzero]
    exact T.map_zero)
  dsimp only [T] at h
  simp only [bellmanPositionEquiv_fderiv_position s hs φ (hφ.differentiable (by simp)),
    bellmanPositionEquiv_fderiv_velocity_twice s hs φ hφ] at h
  have hfactor : (∫ q : BellmanPuncturedPlane,
      q.val.2 * (s * fderiv ℝ φ (T q.val) (1, 0)) ∂μ) =
      s * ∫ q : BellmanPuncturedPlane, q.val.2 * fderiv ℝ φ (T q.val) (1, 0) ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext q
    ring
  rw [hfactor] at h
  rw [H.measurableEmbedding.integral_map,
    integral_smul_measure, H.measurableEmbedding.integral_map,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
  change (∫ q : BellmanPuncturedPlane, q.val.2 * fderiv ℝ φ (T q.val) (1, 0) ∂μ) +
    s⁻¹ * (∫ q : BellmanPuncturedPlane,
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (T q.val) (0, 1) ∂η) = 0
  grind

/-! # Ratio-only dependence of the Bellman admissible degree set -/

/-- Division by a positive position scale gives the literal finite measure multiplier. -/
theorem bellman_ofReal_div a s (hs : 0 < s) :
    ENNReal.ofReal (a / s) = ENNReal.ofReal s⁻¹ * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  ring

/-- Literal position rescaling transports unnormalized adjoint pairs with both bounds divided. -/
theorem IsBellmanAdjointPair.rescale_position {lam Lam β}
    {μ η} (hp : IsBellmanAdjointPair lam Lam β μ η)
    s hs :
    IsBellmanAdjointPair (lam / s) (Lam / s) β
      (Measure.map (bellmanPositionHomeomorph s hs) μ)
      (ENNReal.ofReal s⁻¹ • Measure.map (bellmanPositionHomeomorph s hs) η) := by
  let H := bellmanPositionHomeomorph s hs
  rcases hp with ⟨hμ, hη, hne, hlo, hhi, hstat, hdμ, hdη⟩
  refine ⟨hμ.map_homeomorph H,
    (hη.map_homeomorph H).smul _ ENNReal.ofReal_ne_top,
    Or.inl ((Measure.map_ne_zero_iff H.measurable.aemeasurable).mpr
      (IsBellmanAdjointPair.left_ne_zero ⟨hμ, hη, hne, hlo, hhi, hstat, hdμ, hdη⟩)), ?_, ?_,
    hstat.map_position s hs, hdμ.map_position s hs, (hdη.map_position s hs).smul _⟩
  · rw [bellman_ofReal_div lam s hs, ← smul_smul]
    apply smul_le_smul_left
    have h := Measure.map_mono hlo H.measurable
    rwa [Measure.map_smul _ H.measurable.aemeasurable] at h
  · rw [bellman_ofReal_div Lam s hs, ← smul_smul]
    apply smul_le_smul_left
    have h := Measure.map_mono hhi H.measurable
    rwa [Measure.map_smul _ H.measurable.aemeasurable] at h

/-! # Compact anisotropic sublevel sets away from the puncture -/

/-- A positive gauge is equivalent to being off the origin. -/
theorem bellmanGauge_pos q (hq : q ≠ (0, 0)) : 0 < bellmanGauge q := Real.rpow_pos_of_pos
    (lt_of_le_of_ne (bellmanGaugePower_nonneg q)
      (Ne.symm ((bellmanGaugePower_eq_zero_iff q).not.mpr hq))) _

/-- The gauge is nonnegative everywhere. -/
theorem bellmanGauge_nonneg q : 0 ≤ bellmanGauge q :=
  Real.rpow_nonneg (bellmanGaugePower_nonneg q) _

private theorem abs_le_of_even_pow_bound (x C : ℝ) (hC : 0 ≤ C) n
    (hn : n ≠ 0) (he : Even n) (hx : x ^ n ≤ C) : |x| ≤ C + 1 := by
  rcases le_or_gt |x| 1 with h | h
  · linarith
  · have hp := le_self_pow₀ h.le hn
    rw [he.pow_abs] at hp
    linarith

/-- Polynomial sublevel sets are compact in the literal ambient product plane. -/
theorem bellmanGaugePower_sublevel_isCompact C (hC : 0 ≤ C) :
    IsCompact {q : ℝ × ℝ | bellmanGaugePower q ≤ C} := by
  apply ((isCompact_Icc : IsCompact (Icc (-C - 1) (C + 1))).prod
    (isCompact_Icc : IsCompact (Icc (-C - 1) (C + 1)))).of_isClosed_subset
      (isClosed_le bellmanGaugePower_continuous continuous_const)
  intro q hq
  have hx' := abs_le_of_even_pow_bound q.1 C hC 2 (by decide) (by decide) (by
    change q.1 ^ 2 + q.2 ^ 6 ≤ C at hq
    linarith only [hq, Even.pow_nonneg (by decide : Even 6) q.2])
  have hv' := abs_le_of_even_pow_bound q.2 C hC 6 (by decide) (by decide) (by
    change q.1 ^ 2 + q.2 ^ 6 ≤ C at hq
    linarith only [hq, sq_nonneg q.1])
  rcases abs_le.mp hx' with ⟨hxl, hxu⟩
  grind

/-- The closed anisotropic shell is compact in the ambient plane. -/
theorem bellmanGauge_shell_isCompact a b :
    IsCompact {q : ℝ × ℝ | a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b} := by
  apply IsCompact.of_isClosed_subset
    (bellmanGaugePower_sublevel_isCompact (max 0 (b ^ 6)) (le_max_left _ _))
      ((isClosed_le continuous_const bellmanGauge_continuous).inter
        (isClosed_le bellmanGauge_continuous continuous_const))
  intro q hq
  change bellmanGaugePower q ≤ _
  rw [← bellmanGauge_pow_six]
  exact (pow_le_pow_left₀ (bellmanGauge_nonneg q) hq.2 6).trans (le_max_right _ _)

/-! # Dyadic annuli cover every nonzero homogeneous measure -/

/-- The source's closed unit annulus on the punctured carrier. -/
def bellmanUnitAnnulus : Set BellmanPuncturedPlane :=
  {q | 1 ≤ bellmanGauge q.val ∧ bellmanGauge q.val ≤ 2}

/-- A dyadic annulus is the literal dilation image of the unit annulus. -/
def bellmanDyadicAnnulus (j : ℤ) : Set BellmanPuncturedPlane :=
  bellmanDilation (2 ^ j) (zpow_pos (by norm_num) j) '' bellmanUnitAnnulus

/-- Closed positive-radius shells are compact on the punctured carrier. -/
theorem bellman_shell_punctured_isCompact a b (ha : 0 < a) :
    IsCompact {q : BellmanPuncturedPlane | a ≤ bellmanGauge q.val ∧
      bellmanGauge q.val ≤ b} := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage'
    (bellmanGauge_shell_isCompact a b)
  intro q hq
  refine ⟨⟨q, ?_⟩, rfl⟩
  intro he
  have hn := hq.1
  rw [he] at hn
  norm_num [bellmanGauge, bellmanGaugePower] at hn
  linarith only [hn, ha]

/-- The closed unit annulus is compact. -/
theorem bellmanUnitAnnulus_isCompact : IsCompact bellmanUnitAnnulus :=
  bellman_shell_punctured_isCompact 1 2 (by norm_num)

/-- Membership in a dyadic annulus is the corresponding gauge interval. -/
theorem mem_bellmanDyadicAnnulus_iff j q :
    q ∈ bellmanDyadicAnnulus j ↔
      2 ^ j ≤ bellmanGauge q.val ∧ bellmanGauge q.val ≤ 2 * 2 ^ j := by
  let r : ℝ := 2 ^ j
  have hr : 0 < r := zpow_pos (by norm_num) _
  constructor
  · rintro ⟨p, hp, rfl⟩
    change r ≤ bellmanGauge (bellmanPlaneDilation r p.val) ∧
      bellmanGauge (bellmanPlaneDilation r p.val) ≤ 2 * r
    rw [bellmanGauge_dilation r hr]
    exact ⟨by nlinarith only [hp.1, hr], by nlinarith only [hp.2, hr]⟩
  · intro hq
    let T := bellmanDilationHomeomorph r hr
    refine ⟨T.symm q, ?_, T.apply_symm_apply q⟩
    have he := by
      have h := bellmanGauge_dilation r hr (T.symm q).val
      change bellmanGauge (T (T.symm q)).val = _ at h
      rw [T.apply_symm_apply] at h
      exact h
    constructor <;> nlinarith only [hq.1, hq.2, he, hr]

/-- Every punctured point belongs to some dyadic annulus. -/
theorem bellmanDyadicAnnulus_iUnion : (⋃ j : ℤ, bellmanDyadicAnnulus j) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (bellmanGauge_pos q.val q.property)
    (by norm_num : (1 : ℝ) < 2)
  apply mem_iUnion.mpr
  refine ⟨j, (mem_bellmanDyadicAnnulus_iff j q).mpr ⟨hj.1, ?_⟩⟩
  simpa [zpow_add₀, zpow_one, mul_comm] using hj.2.le

/-! # One smooth radial cutoff for all homogeneous pairs -/

/-! # Strictly positive annular normalization of homogeneous Radon measures -/

/-- A compact ambient cutoff away from the origin remains compact on the punctured carrier. -/
theorem bellman_annular_test_compact (chi : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4}) :
    HasCompactSupport (fun q : BellmanPuncturedPlane => chi q.val) := by
  apply bellman_test_compact_subtype hc
  intro q hq he
  have h := (hs hq).1
  rw [he] at h
  norm_num [bellmanGauge, bellmanGaugePower] at h

open scoped ENNReal NNReal

/-! # Uniform compact bounds from bounded degrees and one annular mass bound -/

/-- Adjacent dyadic radii differ by exactly two. -/
theorem bellman_dyadic_succ (j : ℤ) : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

/-- Open thick dyadic annuli supply the finite compact-cover argument. -/
def bellmanOpenDyadicAnnulus (j : ℤ) : Set BellmanPuncturedPlane :=
  {q | 2 ^ j < bellmanGauge q.val ∧ bellmanGauge q.val < 4 * 2 ^ j}

/-- Every open thick annulus is open in the punctured topology. -/
theorem bellmanOpenDyadicAnnulus_isOpen j : IsOpen (bellmanOpenDyadicAnnulus j) :=
  (isOpen_lt continuous_const (bellmanGauge_continuous.comp continuous_subtype_val)).inter
    (isOpen_lt (bellmanGauge_continuous.comp continuous_subtype_val) continuous_const)

/-- Thick dyadic annuli cover the punctured plane by open sets. -/
theorem bellmanOpenDyadicAnnulus_iUnion :
    (⋃ j : ℤ, bellmanOpenDyadicAnnulus j) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (bellmanGauge_pos q.val q.property)
    (by norm_num : (1 : ℝ) < 2)
  have he : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
    convert bellman_dyadic_succ (j - 1) using 1
    congr 1
    omega
  have hr : 0 < (2 : ℝ) ^ (j - 1) := zpow_pos (by norm_num) _
  refine mem_iUnion.mpr ⟨j - 1, ?_⟩
  rw [bellman_dyadic_succ] at hj
  constructor <;> nlinarith only [he, hr, hj.1, hj.2]

/-- Each thick annulus is covered by two adjacent closed source annuli. -/
theorem bellmanOpenDyadicAnnulus_subset j :
    bellmanOpenDyadicAnnulus j ⊆ bellmanDyadicAnnulus j ∪ bellmanDyadicAnnulus (j + 1) := by
  intro q hq
  rcases le_or_gt (bellmanGauge q.val) (2 * (2 : ℝ) ^ j) with h | h
  · exact Or.inl ((mem_bellmanDyadicAnnulus_iff j q).mpr ⟨hq.1.le, h⟩)
  · apply Or.inr
    apply (mem_bellmanDyadicAnnulus_iff (j + 1) q).mpr
    rw [bellman_dyadic_succ]
    exact ⟨h.le, by linarith only [hq.2]⟩

/-- Fixed positive dilation factors are uniformly bounded over a bounded degree interval. -/
theorem bellman_degree_factor_bounded r (hr : 0 < r) (a b : ℝ) :
    ∃ C : ℝ≥0, ∀ beta ∈ Icc a b, ENNReal.ofReal (r ^ (4 - beta)) ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((Real.continuous_const_rpow hr.ne').comp (continuous_const.sub continuous_id)).continuousOn
  refine ⟨⟨max 0 M, le_max_left _ _⟩, ?_⟩
  intro beta hbeta
  exact (ENNReal.ofReal_le_ofReal ((hM (mem_image_of_mem _ hbeta)).trans (le_max_right _ _))).trans_eq (ENNReal.ofReal_eq_coe_nnreal (le_max_left 0 M))

/-! # Common annular normalization and compact bounds for homogeneous adjoint pairs -/

end HypoellipticAleksandrov.KineticAleksandrov
