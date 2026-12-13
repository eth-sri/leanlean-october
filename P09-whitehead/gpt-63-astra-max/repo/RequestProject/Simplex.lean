module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Operator.Banach
public import RequestProject.Attachment

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains

/-- The standard simplex in its actual dimension, obtained by omitting the first barycentric coordinate. -/
def reducedSimplex n : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Reinsert the first barycentric coordinate into reduced simplex coordinates. -/
def reducedSimplexToStandard n (x : reducedSimplex n) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Fin.cons (1 - ∑ i, x.val i) x.val,
    (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_nonneg.mpr x.property.2
      · exact x.property.1 j),
    (by simp [Fin.sum_univ_succ])⟩

/-- Omit the first barycentric coordinate. -/
def standardSimplexToReduced n (z : stdSimplex ℝ (Fin (n + 1))) :
    reducedSimplex n :=
  ⟨fun i => z.val i.succ, (fun i => z.property.1 i.succ), by
    have hs := z.property.2
    rw [Fin.sum_univ_succ] at hs
    have h0 := z.property.1 0
    linarith⟩

/-- The actual standard simplex is homeomorphic to the reduced-coordinate simplex. -/
def reducedSimplexHomeomorph n :
    reducedSimplex n ≃ₜ stdSimplex ℝ (Fin (n + 1)) where
  toFun := reducedSimplexToStandard n
  invFun := standardSimplexToReduced n
  left_inv x := rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hs := z.property.2
      rw [Fin.sum_univ_succ] at hs
      change 1 - ∑ j : Fin n, z.val j.succ = z.val 0
      linarith
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    exact Continuous.subtype_mk (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val) _

/-- The reduced simplex is closed in its ambient finite-dimensional space. -/
theorem reducedSimplex_isClosed n : IsClosed (reducedSimplex n) := by
  change IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
  apply IsClosed.inter
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

/-- The reduced simplex is convex. -/
theorem reducedSimplex_convex n : Convex ℝ (reducedSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · erw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hax := mul_le_mul_of_nonneg_left hx.2 ha
    have hby := mul_le_mul_of_nonneg_left hy.2 hb
    nlinarith

/-- The reduced simplex is compact. -/
theorem reducedSimplex_isCompact n : IsCompact (reducedSimplex n) := by
  letI := (reducedSimplexHomeomorph n).symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- The reduced simplex is bounded. -/
theorem reducedSimplex_isBounded n : Bornology.IsBounded (reducedSimplex n) :=
  (reducedSimplex_isCompact n).isBounded

/-- Strict reduced-coordinate inequalities define the simplex interior candidate. -/
def reducedSimplexPositive n : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

 theorem reducedSimplexPositive_isOpen n : IsOpen (reducedSimplexPositive n) := by
  change IsOpen ({x : Fin n → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1})
  apply IsOpen.inter
  · simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

 theorem reducedSimplexPositive_subset n : reducedSimplexPositive n ⊆ reducedSimplex n :=
  fun _ hx => ⟨fun i => le_of_lt (hx.1 i), le_of_lt hx.2⟩

/-- The reduced simplex has nonempty interior, including dimension zero. -/
theorem reducedSimplex_interior_nonempty n : (interior (reducedSimplex n)).Nonempty := by
  let c : ℝ := 1 / (n + 1)
  have hc : 0 < c := by positivity
  have hsum : (∑ _ : Fin n, c) < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    grind
  have hx : (fun _ : Fin n => c) ∈ reducedSimplexPositive n := ⟨fun _ => hc, hsum⟩
  exact ⟨_, (interior_maximal (reducedSimplexPositive_subset n)
    (reducedSimplexPositive_isOpen n)) hx⟩

/-- A genuine ambient homeomorphism takes the reduced simplex to the closed unit ball,
its interior to the open unit ball and its frontier to the unit sphere. -/
theorem reducedSimplex_exists_ball_homeomorph n :
    ∃ h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      h '' interior (reducedSimplex n) = Metric.ball 0 1 ∧
      h '' reducedSimplex n = Metric.closedBall 0 1 ∧
      h '' frontier (reducedSimplex n) = Metric.sphere 0 1 := by
  obtain ⟨h, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (reducedSimplex_convex n) (reducedSimplex_interior_nonempty n) (reducedSimplex_isBounded n)
  rw [(reducedSimplex_isClosed n).closure_eq] at hc
  exact ⟨h, hi, hc, hf⟩

/-- The strict-coordinate description is exactly the reduced simplex interior. -/
theorem reducedSimplex_interior_eq n :
    interior (reducedSimplex n) = reducedSimplexPositive n := by
  apply Set.Subset.antisymm
  · intro x hx
    constructor
    · intro i
      have hi := interior_mono (show reducedSimplex n ⊆
          (Function.eval i) ⁻¹' Set.Ici 0 from fun _ h => h.1 i) hx
      have ht := (isOpenMap_eval i).interior_preimage_subset_preimage_interior hi
      simp_all
    · cases n with
      | zero => simp
      | succ n =>
        let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
          { toFun := fun y => ∑ i, y i
            map_add' := by simp [Finset.sum_add_distrib]
            map_smul' := by simp [Finset.mul_sum]
            cont := continuous_finset_sum _ fun i _ => continuous_apply i }
        have hs : Function.Surjective L := by
          intro r
          refine ⟨Pi.single 0 r, ?_⟩
          simp [L, Pi.single_apply, Finset.sum_ite_eq']
        have hi := interior_mono (show reducedSimplex (n + 1) ⊆
            L ⁻¹' Set.Iic 1 from fun _ h => h.2) hx
        have ht := (L.isOpenMap hs).interior_preimage_subset_preimage_interior hi
        have ht' : L x < 1 := by simp_all
        exact ht'
  · exact interior_maximal (reducedSimplexPositive_subset n) (reducedSimplexPositive_isOpen n)

/-- Reinserted barycentric coordinates are all positive exactly on the reduced simplex interior. -/
theorem reducedSimplexToStandard_positive_iff n x :
    (∀ i, 0 < (reducedSimplexToStandard n x).val i) ↔ x.val ∈ interior (reducedSimplex n) := by
  rw [reducedSimplex_interior_eq]
  change (∀ i : Fin (n + 1), 0 < (Fin.cons (1 - (∑ j : Fin n, x.val j)) x.val : Fin (n + 1) → ℝ) i) ↔
    (∀ j, 0 < x.val j) ∧ ∑ j, x.val j < 1
  constructor
  · intro h
    constructor
    · intro j
      exact h j.succ
    · simpa using h 0
  · rintro ⟨hp, hs⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp_all
    · simp_all

/-- The actual ambient homeomorphism furnished by the proved convex-simplex parametrization. -/
def reducedSimplexBallAmbient n :=
  (reducedSimplex_exists_ball_homeomorph n).choose

 theorem reducedSimplexBallAmbient_properties n :
    reducedSimplexBallAmbient n '' interior (reducedSimplex n) = Metric.ball 0 1 ∧
    reducedSimplexBallAmbient n '' reducedSimplex n = Metric.closedBall 0 1 ∧
    reducedSimplexBallAmbient n '' frontier (reducedSimplex n) = Metric.sphere 0 1 :=
  (reducedSimplex_exists_ball_homeomorph n).choose_spec

/-- The standard simplex, in every dimension, is homeomorphic to the closed unit ball. -/
def standardSimplexClosedBallHomeomorph n :=
  (reducedSimplexHomeomorph n).symm.trans
    (((reducedSimplexBallAmbient n).image (reducedSimplex n)).trans
      (Homeomorph.setCongr (reducedSimplexBallAmbient_properties n).2.1))

 theorem standardSimplexClosedBallHomeomorph_val n
    z :
    (standardSimplexClosedBallHomeomorph n z).val =
      reducedSimplexBallAmbient n (standardSimplexToReduced n z).val := rfl

/-- Positive barycentric coordinates correspond exactly to the open unit ball. -/
theorem standardSimplexClosedBallHomeomorph_positive_iff n
    z :
    (∀ i, 0 < z.val i) ↔ (standardSimplexClosedBallHomeomorph n z).val ∈ Metric.ball 0 1 := by
  have hz := (reducedSimplexHomeomorph n).apply_symm_apply z
  have hp := reducedSimplexToStandard_positive_iff n (standardSimplexToReduced n z)
  change (∀ i, 0 < (reducedSimplexHomeomorph n
      ((reducedSimplexHomeomorph n).symm z)).val i) ↔ _ at hp
  rw [hz] at hp
  rw [hp, standardSimplexClosedBallHomeomorph_val,
    ← (reducedSimplexBallAmbient_properties n).1]
  simp

end FiniteChains

namespace FiniteChains.TopologicalSingular

/-- The finite-support simplex and the barycentric-coordinate simplex have the same topology. -/
def simplexCoordinates n :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      ext x
      simp [stdSimplex]))

@[simp] theorem simplexCoordinates_apply n
    z :
    (simplexCoordinates n z).val = z.weights := rfl

/-- Barycentric coordinates commute with maps of vertex sets. -/
theorem simplexCoordinates_map {n m : ℕ} f
    z :
    simplexCoordinates m (Convexity.StdSimplex.map f z) =
      stdSimplex.map f (simplexCoordinates n z) := by
  apply Subtype.ext
  funext i
  change (Finsupp.mapDomain f z.weights) i = (FunOnFinite.linearMap ℝ ℝ f z.weights) i
  simp [FunOnFinite.linearMap_apply_apply, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter, eq_comm]

@[simp] theorem simplexCoordinates_symm_weights_apply n
    z i :
    ((simplexCoordinates n).symm z).weights i = z.val i := congrArg (fun w : stdSimplex ℝ (Fin (n + 1)) => w.val i)
    ((simplexCoordinates n).apply_symm_apply z)

end FiniteChains.TopologicalSingular

namespace FiniteChains.OrderTriangleDisk

open scoped unitInterval Topology
open RelativeAttachment Topology

/-! Explicit disk coordinates for strict order triangles. -/

abbrev Triangle := stdSimplex ℝ (Fin 3)

abbrev Square := Fin 2 → I

def parametrization : C(Square, Triangle) where
  toFun z := ⟨![1 - (z 1), (z 1) * (1 - (z 0)),
      (z 1) * (z 0)], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (z 1).property.2
      · exact mul_nonneg (z 1).property.1 (sub_nonneg.mpr (z 0).property.2)
      · exact mul_nonneg (z 1).property.1 (z 0).property.1
    · rw [Fin.sum_univ_three]
      dsimp
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem coordinate_sum (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 :=
  (Fin.sum_univ_three z.val).symm.trans z.property.2

theorem remaining_nonneg (z : Triangle) : 0 ≤ 1 - z.val 0 := by
  have hs := coordinate_sum z
  linarith [z.property.1 1, z.property.1 2]

theorem remaining_zero (z : Triangle) (h : 1 - z.val 0 = 0) :
    z.val 1 = 0 ∧ z.val 2 = 0 := by
  have hs := coordinate_sum z
  constructor <;> linarith [z.property.1 1, z.property.1 2]

def sectionPoint (z : Triangle) : Square :=
  ![⟨z.val 2 / (1 - z.val 0), by
      constructor
      · exact div_nonneg (z.property.1 2) (remaining_nonneg z)
      · by_cases h : 1 - z.val 0 = 0
        · simp [h]
        · apply (div_le_one (lt_of_le_of_ne (remaining_nonneg z) (Ne.symm h))).mpr
          have hs := coordinate_sum z
          linarith [z.property.1 1]⟩,
    ⟨1 - z.val 0, remaining_nonneg z, by linarith [z.property.1 0]⟩]

theorem parametrization_section z : parametrization (sectionPoint z) = z := by
  apply Subtype.ext
  funext i
  have hs := coordinate_sum z
  by_cases h : 1 - z.val 0 = 0
  · obtain ⟨h₁, h₂⟩ := remaining_zero z h
    fin_cases i <;> simp [parametrization, sectionPoint, h, h₁, h₂]
    linarith
  · fin_cases i
    · change 1 - (1 - z.val 0) = z.val 0
      ring
    · change (1 - z.val 0) * (1 - z.val 2 / (1 - z.val 0)) = z.val 1
      rw [mul_sub, mul_one, mul_div_cancel₀ _ h]
      linarith
    · exact mul_div_cancel₀ _ h

theorem parametrization_surjective : Function.Surjective parametrization :=
  fun z => ⟨sectionPoint z, parametrization_section z⟩

theorem parametrization_isQuotientMap : IsQuotientMap parametrization :=
  parametrization.continuous.isClosedMap.isQuotientMap
    parametrization.continuous parametrization_surjective

def SquareInterior (z : Square) := ∀ i, (0 : ℝ) < z i ∧ (z i : ℝ) < 1

theorem parametrization_positive_iff z :
    (∀ i, 0 < (parametrization z).val i) ↔ SquareInterior z := by
  constructor
  · intro h
    have h₀ : 0 < 1 - (z 1 : ℝ) := h 0
    have h₁ := h 1
    have h₂ := h 2
    have hxy :=
      (mul_pos_iff.mp h₂).resolve_right
        fun hneg => (not_lt_of_ge (z 1).property.1) hneg.1
    have hy := hxy.1
    have hx := hxy.2
    have hx' := (mul_pos_iff_of_pos_left hy).mp h₁
    intro i
    fin_cases i <;> dsimp <;> constructor <;> linarith
  · intro h i
    fin_cases i
    · exact sub_pos.mpr (h 1).2
    · exact mul_pos (h 1).1 (sub_pos.mpr (h 0).2)
    · exact mul_pos (h 1).1 (h 0).1

theorem parametrization_injective_off_collapsed_side {z w : Square}
    (hz : (z 1 : ℝ) ≠ 0) (h : parametrization z = parametrization w) : z = w := by
  have hy : (z 1) = (w 1 : ℝ) := by
    have he := congrArg (fun t : Triangle => t.val 0) h
    change 1 - (z 1) = 1 - (w 1 : ℝ) at he
    linarith
  have hx : (z 0) = (w 0 : ℝ) := by
    have he := congrArg (fun t : Triangle => t.val 2) h
    change (z 1) * (z 0 : ℝ) = (w 1) * (w 0) at he
    simp_all
  funext i
  apply Subtype.ext
  fin_cases i <;> simp_all

def squareBallHomeomorph : ClosedUnitBall (Fin 2 → ℝ) ≃ₜ Square where
  toFun x i := ⟨(x.val i + 1) / 2, by
    have hi : |x.val i| ≤ 1 := (norm_le_pi_norm x.val i).trans x.property
    grind⟩
  invFun z := ⟨fun i => 2 * (z i) - 1, by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    grind [Real.norm_eq_abs]⟩
  left_inv x := by
    ring
  right_inv z := by
    ring
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by fun_prop

theorem squareBallHomeomorph_interior x :
    SquareInterior (squareBallHomeomorph x) ↔ ‖x.val‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  constructor
  · intro h i
    have hi := h i
    rw [Real.norm_eq_abs]
    apply abs_lt.mpr
    change 0 < (x.val i + 1) / 2 ∧ (x.val i + 1) / 2 < 1 at hi
    constructor <;> linarith [hi.1, hi.2]
  · intro h i
    have hi := abs_lt.mp (h i)
    change 0 < (x.val i + 1) / 2 ∧ (x.val i + 1) / 2 < 1
    grind

theorem squareBallHomeomorph_boundary z :
    squareBallHomeomorph (unitBoundaryInclusion _ z) =
      (unitBoundarySquareHomeomorph z).val := rfl

def disk :=
  parametrization.comp squareBallHomeomorph.toContinuousMap

theorem disk_positive_iff x :
    (∀ i, 0 < (disk x).val i) ↔ ‖x.val‖ < 1 :=
  (parametrization_positive_iff _).trans (squareBallHomeomorph_interior x)

theorem disk_isQuotientMap : IsQuotientMap disk :=
  parametrization_isQuotientMap.comp squareBallHomeomorph.isQuotientMap

theorem disk_injOn_interior : Set.InjOn disk {x | ‖x.val‖ < 1} := by
  intro x hx y _ h
  simpa using parametrization_injective_off_collapsed_side (ne_of_gt (((squareBallHomeomorph_interior x).mpr hx) 1).1) h

end FiniteChains.OrderTriangleDisk
