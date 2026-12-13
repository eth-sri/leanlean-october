/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GaussianFields.Ambient.Euclidean
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

@[expose] public noncomputable section

namespace GaussianFields

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-!
# GaussianFields Haar basic atoms

Port of the corresponding GaussianFields source module.
-/

/-- A dyadic Haar packet index in `R^d`: scale, cell, and a father/mother signature in each
coordinate. -/
structure HaarIndex (d : Nat) where
  /-- Dyadic scale. -/
  scale : ℤ
  /-- Dyadic spatial cell. -/
  cell : Fin d → ℤ
  /-- Coordinate-wise signature: `false` is the father function, `true` is the mother wavelet. -/
  signature : Fin d → Bool
deriving DecidableEq

/-- A nonzero tensor Haar signature: at least one coordinate uses the mother wavelet. -/
abbrev HaarWaveletSignature (d : Nat) :=
  { signature : Fin d → Bool // signature ≠ fun _ => false }

/-- A dyadic tensor-product Haar wavelet index in `R^d`.  Unlike `HaarIndex`, this excludes the
all-father signature, which is the source of the scale-by-scale redundancy in the raw packet
family. -/
structure HaarWaveletIndex (d : Nat) where
  /-- Dyadic scale. -/
  scale : ℤ
  /-- Dyadic spatial cell. -/
  cell : Fin d → ℤ
  /-- Nonzero coordinate-wise wavelet signature. -/
  signature : HaarWaveletSignature d
deriving DecidableEq

instance instCountable_haarWaveletSignature (d : Nat) :
    Countable (HaarWaveletSignature d) := by
  infer_instance

instance instCountable_haarWaveletIndex (d : Nat) : Countable (HaarWaveletIndex d) := by
  classical
  exact (show Function.Injective
      (fun idx => (idx.scale, idx.cell, idx.signature)) by
    intro idx idx' hidx
    cases idx with
    | mk scale cell signature =>
    cases idx' with
    | mk scale' cell' signature' =>
    grind).countable

/-- Forget the nonzero-signature proof and view a wavelet index as a raw Haar packet index. -/
def HaarWaveletIndex.toHaarIndex {d : Nat} (idx : HaarWaveletIndex d) : HaarIndex d where
  scale := idx.scale
  cell := idx.cell
  signature := idx.signature

theorem HaarWaveletIndex.toHaarIndex_injective {d : Nat} :
    Function.Injective (@HaarWaveletIndex.toHaarIndex d) := by
  intro idx idx' hidx
  cases idx with
  | mk scale cell signature =>
  cases idx' with
  | mk scale' cell' signature' =>
  cases signature with
  | mk sig hsig =>
  cases signature' with
  | mk sig' hsig' =>
  simp [HaarWaveletIndex.toHaarIndex] at hidx
  grind

/-- The dyadic dilation `2^j`. -/
def dyadicPower (j : ℤ) : ℝ :=
  (2 : ℝ) ^ j

theorem dyadicPower_pos (j : ℤ) : 0 < dyadicPower j := by
  unfold dyadicPower
  positivity

theorem dyadicPower_ne_zero (j : ℤ) : dyadicPower j ≠ 0 :=
  ne_of_gt (dyadicPower_pos j)

theorem dyadicPower_add_one (j : ℤ) :
    dyadicPower (j + 1) = 2 * dyadicPower j := by
  unfold dyadicPower
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The one-dimensional `L^2` normalization factor `2^(j/2)`. -/
def haarScaleFactor (j : ℤ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2)

theorem haarScaleFactor_sq (j : ℤ) :
    haarScaleFactor j ^ 2 = dyadicPower j := by
  unfold haarScaleFactor dyadicPower
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  simp

theorem haarScaleFactor_add_one (j : ℤ) :
    haarScaleFactor (j + 1) = Real.sqrt 2 * haarScaleFactor j := by
  unfold haarScaleFactor
  conv_lhs => rhs; equals j / 2 + (1 / 2) =>
    norm_num
    ring
  rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), ← Real.sqrt_eq_rpow]
  ring

/-- The one-dimensional Haar father function `1_[0,1)`. -/
def haarFather1D : ℝ → ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) 1) fun _ => (1 : ℝ)

/-- The one-dimensional Haar mother function `1_[0,1/2) - 1_[1/2,1)`. -/
def haarMother1D : ℝ → ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) -
    Set.indicator (Set.Ico (1 / 2 : ℝ) 1) fun _ => (1 : ℝ)

@[fun_prop]
theorem measurable_haarFather1D : Measurable haarFather1D := by
  unfold haarFather1D
  exact measurable_const.indicator measurableSet_Ico

@[fun_prop]
theorem measurable_haarMother1D : Measurable haarMother1D := by
  unfold haarMother1D
  exact (measurable_const.indicator measurableSet_Ico).sub
    (measurable_const.indicator measurableSet_Ico)

theorem integrable_haarFather1D :
    Integrable haarFather1D volume := by
  exact (integrableOn_const
    (by
      simp)).integrable_indicator measurableSet_Ico

theorem integrable_haarMother1D :
    Integrable haarMother1D volume := by
  refine Integrable.sub ?_ ?_
  · exact (integrableOn_const
      (by
        simp)).integrable_indicator measurableSet_Ico
  · exact (integrableOn_const
      (by
        simp)).integrable_indicator measurableSet_Ico

theorem haarFather1D_sq (x : ℝ) :
    haarFather1D x ^ 2 = haarFather1D x := by
  by_cases hx : x ∈ Set.Ico 0 1
  · simp [haarFather1D, hx]
  · simp [haarFather1D, hx]

theorem haarMother1D_sq (x : ℝ) :
    haarMother1D x ^ 2 = haarFather1D x := by
  let leftHalf := Set.Ico (0 : ℝ) (1 / 2)
  let rightHalf := Set.Ico (1 / 2 : ℝ) 1
  let unitInterval := Set.Ico (0 : ℝ) 1
  have hleft_not_right : ∀ {x : ℝ}, x ∈ leftHalf → x ∉ rightHalf := by
    intro y hyLeft hyRight
    exact (not_le_of_gt hyLeft.2) hyRight.1
  have hleft_unit : ∀ {x : ℝ}, x ∈ leftHalf → x ∈ unitInterval := by
    intro y hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  have hright_unit : ∀ {x : ℝ}, x ∈ rightHalf → x ∈ unitInterval := by
    intro y hy
    exact ⟨by linarith [hy.1], hy.2⟩
  by_cases hxLeft : x ∈ leftHalf
  · have hxRight := hleft_not_right hxLeft
    have hxUnit := hleft_unit hxLeft
    have hxLeft' := hxLeft
    have hxRight' := hxRight
    have hxUnit' := hxUnit
    change (((Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
          (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) ^ 2 =
        (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)
    rw [Set.indicator_of_mem hxLeft', Set.indicator_of_notMem hxRight',
      Set.indicator_of_mem hxUnit']
    norm_num
  · by_cases hxRight : x ∈ rightHalf
    · have hxUnit := hright_unit hxRight
      have hxRight' := hxRight
      have hxUnit' := hxUnit
      change (((Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
            (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) ^ 2 =
          (Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) x)
      rw [Set.indicator_of_notMem hxLeft, Set.indicator_of_mem hxRight',
        Set.indicator_of_mem hxUnit']
      norm_num
    · have hxUnit : x ∉ unitInterval := by
        intro hx
        by_cases hxMid : x < (1 / 2 : ℝ)
        · exact hxLeft ⟨hx.1, hxMid⟩
        · exact hxRight ⟨le_of_not_gt hxMid, hx.2⟩
      change (((Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
            (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) ^ 2 =
          (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)
      rw [Set.indicator_of_notMem (by assumption), Set.indicator_of_notMem hxRight,
        Set.indicator_of_notMem hxUnit]
      norm_num

theorem haarFather1D_mul_haarMother1D (x : ℝ) :
    haarFather1D x * haarMother1D x = haarMother1D x := by
  let leftHalf := Set.Ico (0 : ℝ) (1 / 2)
  let rightHalf := Set.Ico (1 / 2 : ℝ) 1
  let unitInterval := Set.Ico (0 : ℝ) 1
  have hleft_unit : ∀ {x : ℝ}, x ∈ leftHalf → x ∈ unitInterval := by
    intro y hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  have hright_unit : ∀ {x : ℝ}, x ∈ rightHalf → x ∈ unitInterval := by
    intro y hy
    exact ⟨by linarith [hy.1], hy.2⟩
  have hleft_not_right : ∀ {x : ℝ}, x ∈ leftHalf → x ∉ rightHalf := by
    intro y hyLeft hyRight
    exact (not_le_of_gt hyLeft.2) hyRight.1
  by_cases hxLeft : x ∈ leftHalf
  · have hxRight := hleft_not_right hxLeft
    have hxUnit := hleft_unit hxLeft
    have hxLeft' := hxLeft
    have hxRight' := hxRight
    have hxUnit' := hxUnit
    change ((Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) x *
        ((Set.Ico 0 (1 / 2)).indicator (fun _ => 1) x -
          (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) =
        (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
          (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)
    rw [Set.indicator_of_mem hxUnit', Set.indicator_of_mem hxLeft',
      Set.indicator_of_notMem hxRight']
    norm_num
  · by_cases hxRight : x ∈ rightHalf
    · have hxUnit := hright_unit hxRight
      have hxRight' := hxRight
      have hxUnit' := hxUnit
      change ((Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) x *
          ((Set.Ico 0 (1 / 2)).indicator (fun _ => 1) x -
            (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) =
          (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
            (Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) x)
      rw [Set.indicator_of_mem hxUnit', Set.indicator_of_notMem hxLeft,
        Set.indicator_of_mem hxRight']
      norm_num
    · have hxUnit : x ∉ unitInterval := by
        intro hx
        by_cases hxMid : x < (1 / 2 : ℝ)
        · exact hxLeft ⟨hx.1, hxMid⟩
        · exact hxRight ⟨le_of_not_gt hxMid, hx.2⟩
      change ((Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) x *
          ((Set.Ico 0 (1 / 2)).indicator (fun _ => 1) x -
            (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) =
          (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
            (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)
      rw [Set.indicator_of_notMem hxUnit, Set.indicator_of_notMem (by assumption),
        Set.indicator_of_notMem hxRight]
      norm_num

theorem haarMother1D_mul_haarFather1D (x : ℝ) :
    haarMother1D x * haarFather1D x = haarMother1D x := by
  rw [mul_comm, haarFather1D_mul_haarMother1D]

theorem integral_haarFather1D :
    ∫ x : ℝ, haarFather1D x ∂volume = 1 := by
  simp [haarFather1D, integral_indicator_const, MeasureTheory.measureReal_def, Real.volume_Ico]

theorem integral_haarMother1D :
    ∫ x : ℝ, haarMother1D x ∂volume = 0 := by
  rw [haarMother1D]
  change ∫ x : ℝ,
      (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
        (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x ∂volume = 0
  rw [integral_sub]
  · rw [integral_indicator_const, integral_indicator_const]
    · norm_num
    · exact measurableSet_Ico
    · exact measurableSet_Ico
  · exact (integrableOn_const
      (by
        simp)).integrable_indicator measurableSet_Ico
  · exact (integrableOn_const
      (by
        simp)).integrable_indicator measurableSet_Ico

/-- Change variables in the full-line Lebesgue integral under an affine map. -/
theorem integral_comp_mul_add_volume {a b : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ)
    (hf : Integrable f volume) :
    ∫ x : ℝ, f (a * x + b) ∂volume =
      |a⁻¹| * ∫ y : ℝ, f y ∂volume := by
  have hmap :
      Measure.map (a * · + b) volume =
        ENNReal.ofReal |a⁻¹| • volume := by
    trans Measure.map (· + b)
      (Measure.map (a * ·) volume)
    · rw [Measure.map_map]
      · rfl
      · fun_prop
      · fun_prop
    rw [Real.map_volume_mul_left ha, Measure.map_smul _
          (by fun_prop),
      map_add_right_eq_self]
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => a * x + b) volume)
    ?_]
  · simp [hmap, integral_smul_measure]
  · exact hmap ▸ (hf.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable

theorem integral_haarFather1D_mul_self :
    ∫ x : ℝ, haarFather1D x * haarFather1D x ∂volume = 1 := by
  refine Eq.trans ?_ integral_haarFather1D
  refine integral_congr_ae (ae_of_all _ ?_)
  intro x
  show haarFather1D x * haarFather1D x = haarFather1D x
  rw [← pow_two, haarFather1D_sq]

theorem integral_haarMother1D_mul_self :
    ∫ x : ℝ, haarMother1D x * haarMother1D x ∂volume = 1 := by
  refine Eq.trans ?_ integral_haarFather1D
  refine integral_congr_ae (ae_of_all _ ?_)
  intro x
  show haarMother1D x * haarMother1D x = haarFather1D x
  rw [← pow_two, haarMother1D_sq]

theorem integral_haarFather1D_mul_haarMother1D :
    ∫ x : ℝ, haarFather1D x * haarMother1D x ∂volume = 0 := by
  refine Eq.trans ?_ integral_haarMother1D
  refine integral_congr_ae (ae_of_all _ ?_)
  exact haarFather1D_mul_haarMother1D

theorem integral_haarMother1D_mul_haarFather1D :
    ∫ x : ℝ, haarMother1D x * haarFather1D x ∂volume = 0 := by
  refine Eq.trans ?_ integral_haarMother1D
  refine integral_congr_ae (ae_of_all _ ?_)
  exact haarMother1D_mul_haarFather1D

/-- The father function is the sum of its two dyadic children. -/
theorem haarFather1D_refine (x : ℝ) :
    haarFather1D x =
      haarFather1D (2 * x) + haarFather1D (2 * x - 1) := by
  by_cases hx : x ∈ Set.Ico 0 (1 / 2)
  · have hxUnit : x ∈ Set.Ico 0 1 := ⟨hx.1, by linarith [hx.2]⟩
    have h2x : 2 * x ∈ Set.Ico 0 1 := by grind
    have h2x1 : 2 * x - 1 ∉ Set.Ico 0 1 := by
      intro h
      linarith [h.1, hx.2]
    simp [haarFather1D, hxUnit, h2x, h2x1]
  · by_cases hxRight : x ∈ Set.Ico (1 / 2) 1
    · have hxUnit : x ∈ Set.Ico 0 1 := ⟨by linarith [hxRight.1], hxRight.2⟩
      have h2x : 2 * x ∉ Set.Ico 0 1 := by
        intro h
        linarith [hxRight.1, h.2]
      have h2x1 : 2 * x - 1 ∈ Set.Ico 0 1 := by
        grind
      simp [haarFather1D, hxUnit, h2x, h2x1]
    · have hxUnit : x ∉ Set.Ico 0 1 := by
        intro hunit
        by_cases hlt : x < (1 / 2)
        · exact hx ⟨hunit.1, hlt⟩
        · exact hxRight ⟨le_of_not_gt hlt, hunit.2⟩
      have h2x : 2 * x ∉ Set.Ico 0 1 := by
        intro h
        apply hxUnit
        constructor <;> linarith [h.1, h.2]
      have h2x1 : 2 * x - 1 ∉ Set.Ico 0 1 := by
        intro h
        apply hxUnit
        constructor <;> linarith [h.1, h.2]
      simp [haarFather1D, hxUnit, h2x, h2x1]

/-- The mother function is the difference of the two next-scale father children. -/
theorem haarMother1D_refine (x : ℝ) :
    haarMother1D x =
      haarFather1D (2 * x) - haarFather1D (2 * x - 1) := by
  by_cases hx : x ∈ Set.Ico 0 (1 / 2)
  · have h2x : 2 * x ∈ Set.Ico 0 1 := by grind
    have h2x1 : 2 * x - 1 ∉ Set.Ico 0 1 := by
      intro h
      linarith [h.1, hx.2]
    change ((Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
        (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) =
      (Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) (2 * x) -
        (Set.Ico 0 1).indicator (fun _ => 1) (2 * x - 1)
    rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by
      intro h
      linarith [hx.2, h.1]),
      Set.indicator_of_mem h2x, Set.indicator_of_notMem h2x1]
  · by_cases hxRight : x ∈ Set.Ico (1 / 2) 1
    · have h2x : 2 * x ∉ Set.Ico 0 1 := by
        intro h
        linarith [hxRight.1, h.2]
      have h2x1 : 2 * x - 1 ∈ Set.Ico 0 1 := by
        grind
      change ((Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
          (Set.Ico (1 / 2) 1).indicator (fun _ => 1) x) =
        (Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) (2 * x) -
          (Set.Ico 0 1).indicator (fun _ => 1) (2 * x - 1)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hxRight,
        Set.indicator_of_notMem h2x, Set.indicator_of_mem h2x1]
    · dsimp [GaussianFields.haarFather1D, GaussianFields.haarMother1D]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxRight,
        Set.indicator_of_notMem (by
          intro h
          apply hx
          constructor <;> linarith [h.1, h.2]), Set.indicator_of_notMem (by
          intro h
          apply hxRight
          constructor <;> linarith [h.1, h.2])]

/-- On the left dyadic child, the parent mother is identically `1`, so multiplying by it leaves
the child mother unchanged. -/
theorem haarMother1D_mul_left_child (y : ℝ) :
    haarMother1D y * haarMother1D (2 * y) = haarMother1D (2 * y) := by
  by_cases hsupport : 2 * y ∈ Set.Ico 0 1
  · change ((Set.Ico 0 (1 / 2)).indicator (fun _ => 1) y -
        (Set.Ico (1 / 2) 1).indicator (fun _ => 1) y) *
        haarMother1D (2 * y) = _
    rw [Set.indicator_of_mem (by grind), Set.indicator_of_notMem (by
      intro hy
      linarith [hy.1, hsupport.2])]
    ring
  · rw [show haarMother1D (2 * y) = 0 by
      have hsq : haarMother1D (2 * y) ^ 2 = 0 := by
        rw [haarMother1D_sq]
        simp [haarFather1D, hsupport]
      nlinarith [sq_nonneg (haarMother1D (2 * y))],
      mul_zero]

/-- On the right dyadic child, the parent mother is identically `-1`, so multiplying by it negates
the child mother. -/
theorem haarMother1D_mul_right_child (y : ℝ) :
    haarMother1D y * haarMother1D (2 * y - 1) = -haarMother1D (2 * y - 1) := by
  by_cases hsupport : 2 * y - 1 ∈ Set.Ico 0 1
  · have hyRight : y ∈ Set.Ico (1 / 2) 1 := by
      grind
    change ((Set.Ico 0 (1 / 2)).indicator (fun _ => 1) y -
        (Set.Ico (1 / 2) 1).indicator (fun _ => 1) y) *
        haarMother1D (2 * y - 1) = _
    rw [Set.indicator_of_notMem (by
      intro hy
      linarith [hy.2, hsupport.1]), Set.indicator_of_mem hyRight]
    ring
  · have hchild : haarMother1D (2 * y - 1) = 0 := by
      have hsq : haarMother1D (2 * y - 1) ^ 2 = 0 := by
        rw [haarMother1D_sq]
        simp [haarFather1D, hsupport]
      nlinarith [sq_nonneg (haarMother1D (2 * y - 1))]
    grind

theorem integrable_haarMother1D_mul_left_child :
    Integrable (fun y => haarMother1D y * haarMother1D (2 * y))
      volume := by
  refine (integrable_haarMother1D.comp_mul_left'
    (by norm_num : (2 : ℝ) ≠ 0)).congr (ae_of_all _ ?_)
  intro y
  exact (haarMother1D_mul_left_child y).symm

theorem integrable_haarMother1D_mul_right_child :
    Integrable (fun y => haarMother1D y * haarMother1D (2 * y - 1))
      (volume : Measure ℝ) := by
  refine ((integrable_haarMother1D.comp_add_right (-1)).comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).neg.congr (ae_of_all _ ?_)
  intro y
  exact (haarMother1D_mul_right_child y).symm

theorem integral_haarMother1D_mul_left_child :
    ∫ y : ℝ, haarMother1D y * haarMother1D (2 * y) ∂volume = 0 := by
  trans |2⁻¹| * ∫ y : ℝ, haarMother1D y ∂volume
  · trans ∫ y : ℝ, haarMother1D (2 * y) ∂volume
    · refine integral_congr_ae (ae_of_all _ ?_)
      intro y
      exact haarMother1D_mul_left_child y
    simpa using integral_comp_mul_add_volume (a := 2) (b := 0)
      (by norm_num) haarMother1D integrable_haarMother1D
  rw [integral_haarMother1D, mul_zero]

theorem integral_haarMother1D_mul_right_child :
    ∫ y : ℝ, haarMother1D y * haarMother1D (2 * y - 1) ∂volume = 0 := by
  trans ∫ y : ℝ, -haarMother1D (2 * y - 1) ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro y
    exact haarMother1D_mul_right_child y
  rw [integral_neg]
  simp [sub_eq_add_neg, integral_comp_mul_add_volume (a := 2) (b := -1)
    (by norm_num) haarMother1D integrable_haarMother1D, integral_haarMother1D, mul_zero, neg_zero]

/-- Select the father or mother Haar function from a Boolean signature. -/
def haarAtom1D (signature : Bool) : ℝ → ℝ :=
  if signature then haarMother1D else haarFather1D

@[fun_prop]
theorem measurable_haarAtom1D (signature : Bool) : Measurable (haarAtom1D signature) := by
  cases signature <;> simp [haarAtom1D, measurable_haarFather1D, measurable_haarMother1D]

theorem haarAtom1D_sq (signature : Bool) (x : ℝ) :
    haarAtom1D signature x ^ 2 = haarFather1D x := by
  cases signature <;> simp [haarAtom1D, haarFather1D_sq, haarMother1D_sq]

/-- A one-dimensional Haar atom is supported in `[0, 1)`. -/
theorem haarAtom1D_eq_zero_of_notMem_Ico (signature : Bool) {x : ℝ}
    (hx : x ∉ Set.Ico 0 1) :
    haarAtom1D signature x = 0 := by
  cases signature
  · simp [haarAtom1D, haarFather1D, hx]
  · have hsq : haarMother1D x ^ 2 = 0 := by
      rw [haarMother1D_sq]
      simp [haarFather1D, hx]
    have hzero : haarMother1D x = 0 := by
      nlinarith
    simp [haarAtom1D, hzero]

/-- On the left dyadic child, the parent father is identically `1`, so multiplying by it leaves
the child mother unchanged. -/
theorem haarFather1D_mul_left_child_mother (y : ℝ) :
    haarFather1D y * haarMother1D (2 * y) = haarMother1D (2 * y) := by
  by_cases hsupport : 2 * y ∈ Set.Ico 0 1
  · unfold GaussianFields.haarFather1D
    rw [Set.indicator_of_mem (by grind)]
    ring
  · have hchild : haarMother1D (2 * y) = 0 := haarAtom1D_eq_zero_of_notMem_Ico true hsupport
    rw [hchild, mul_zero]

/-- On the right dyadic child, the parent father is identically `1`, so multiplying by it leaves
the child mother unchanged. -/
theorem haarFather1D_mul_right_child_mother (y : ℝ) :
    haarFather1D y * haarMother1D (2 * y - 1) = haarMother1D (2 * y - 1) := by
  by_cases hsupport : 2 * y - 1 ∈ Set.Ico 0 1
  · unfold GaussianFields.haarFather1D
    rw [Set.indicator_of_mem (by grind)]
    ring
  · have hchild : haarMother1D (2 * y - 1) = 0 := haarAtom1D_eq_zero_of_notMem_Ico true hsupport
    rw [hchild, mul_zero]

theorem integrable_haarFather1D_mul_left_child_mother :
    Integrable (fun y => haarFather1D y * haarMother1D (2 * y))
      volume := by
  refine (integrable_haarMother1D.comp_mul_left'
    (by norm_num : (2 : ℝ) ≠ 0)).congr (ae_of_all _ ?_)
  intro y
  exact (haarFather1D_mul_left_child_mother y).symm

theorem integrable_haarFather1D_mul_right_child_mother :
    Integrable (fun y => haarFather1D y * haarMother1D (2 * y - 1))
      (volume : Measure ℝ) := by
  refine ((integrable_haarMother1D.comp_add_right (-1)).comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).congr (ae_of_all _ ?_)
  intro y
  exact (haarFather1D_mul_right_child_mother y).symm

theorem integral_haarFather1D_mul_left_child_mother :
    ∫ y : ℝ, haarFather1D y * haarMother1D (2 * y) ∂volume = 0 := by
  trans |2⁻¹| * ∫ y : ℝ, haarMother1D y ∂volume
  · trans ∫ y : ℝ, haarMother1D (2 * y) ∂volume
    · refine integral_congr_ae (ae_of_all _ ?_)
      intro y
      exact haarFather1D_mul_left_child_mother y
    simpa using integral_comp_mul_add_volume (a := 2) (b := 0)
      (by norm_num) haarMother1D integrable_haarMother1D
  rw [integral_haarMother1D, mul_zero]

theorem integral_haarFather1D_mul_right_child_mother :
    ∫ y : ℝ, haarFather1D y * haarMother1D (2 * y - 1) ∂volume = 0 := by
  trans ∫ y : ℝ, haarMother1D (2 * y - 1) ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro y
    exact haarFather1D_mul_right_child_mother y
  simp [sub_eq_add_neg, integral_comp_mul_add_volume (a := 2) (b := -1)
    (by norm_num) haarMother1D integrable_haarMother1D, integral_haarMother1D, mul_zero]

/-- Distinct integer translates of `[0,1)` are disjoint. -/
theorem not_both_mem_Ico_sub_int {z : ℝ} {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) :
    ¬ (z - k₁ ∈ Set.Ico 0 1 ∧
      z - k₂ ∈ Set.Ico 0 1) := by
  rintro ⟨h₁, h₂⟩
  rcases lt_or_gt_of_ne hk with hklt | hkgt
  · have hle : (k₁ : ℝ) + 1 ≤ k₂ := by
      exact_mod_cast (Int.add_one_le_iff.mpr hklt)
    linarith [h₁.2, h₂.1, hle]
  · have hle : (k₂ : ℝ) + 1 ≤ k₁ := by
      exact_mod_cast (Int.add_one_le_iff.mpr hkgt)
    linarith [h₂.2, h₁.1, hle]

theorem integral_haarAtom1D_mul_haarAtom1D (signature₁ signature₂ : Bool) :
    ∫ x : ℝ, haarAtom1D signature₁ x * haarAtom1D signature₂ x ∂volume =
      if signature₁ = signature₂ then 1 else 0 := by
  cases signature₁ <;> cases signature₂ <;>
    simp [haarAtom1D, integral_haarFather1D_mul_self, integral_haarMother1D_mul_self,
      integral_haarFather1D_mul_haarMother1D, integral_haarMother1D_mul_haarFather1D]

theorem integrable_haarAtom1D_mul_haarAtom1D (signature₁ signature₂ : Bool) :
    Integrable (fun x => haarAtom1D signature₁ x * haarAtom1D signature₂ x)
      volume := by
  cases signature₁ <;> cases signature₂
  · refine integrable_haarFather1D.congr (ae_of_all _ ?_)
    intro x
    simp [haarAtom1D, ← pow_two, haarFather1D_sq]
  · refine integrable_haarMother1D.congr (ae_of_all _ ?_)
    intro x
    simp [haarAtom1D, haarFather1D_mul_haarMother1D]
  · refine integrable_haarMother1D.congr (ae_of_all _ ?_)
    intro x
    simp [haarAtom1D, haarMother1D_mul_haarFather1D]
  · refine integrable_haarFather1D.congr (ae_of_all _ ?_)
    intro x
    simp [haarAtom1D, ← pow_two, haarMother1D_sq]

/-!
# GaussianFields Haar one dimensional refinements

Port of the corresponding GaussianFields source module.
-/

/-- The normalized one-dimensional Haar packet at scale `j`, cell `k`, and signature `signature`. -/
def haar1D (j : ℤ) (k : ℤ) (signature : Bool) : ℝ → ℝ :=
  fun x => haarScaleFactor j * haarAtom1D signature (dyadicPower j * x - (k : ℝ))

/-- The one-dimensional dyadic interval supporting the father packet at scale `j` and cell `k`. -/
def dyadicInterval (j k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) / dyadicPower j) (((k : ℝ) + 1) / dyadicPower j)

theorem mem_dyadicInterval_iff (j k : ℤ) (x : ℝ) :
    x ∈ dyadicInterval j k ↔
      dyadicPower j * x - k ∈ Set.Ico 0 1 := by
  let a := dyadicPower j
  have ha := dyadicPower_pos j
  have hane : a ≠ 0 := ne_of_gt ha
  constructor
  · intro hx
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hx.1 ha.le
      have hk : a * (k / a) = k := by
        field_simp
      linarith
    · have hmul := mul_lt_mul_of_pos_left hx.2 ha
      have hk : a * ((k + 1) / a) = k + 1 := by
        field_simp
      linarith
  · intro hx
    constructor
    · have hle : k ≤ a * x := by linarith [hx.1]
      exact (div_le_iff₀ ha).2 (by simpa [mul_comm] using hle)
    · have hlt : a * x < k + 1 := by linarith [hx.2]
      exact (lt_div_iff₀ ha).2 (by simpa [mul_comm] using hlt)

theorem haar1D_father_eq_indicator_dyadicInterval (j k : ℤ) (x : ℝ) :
    haar1D j k false x =
      haarScaleFactor j *
        Set.indicator (dyadicInterval j k) (fun _ => 1) x := by
  unfold haar1D haarAtom1D haarFather1D
  by_cases hx : x ∈ dyadicInterval j k
  · simp [hx, (mem_dyadicInterval_iff j k x).1 hx]
  · simp [hx, mt (mem_dyadicInterval_iff j k x).2 hx]

@[fun_prop]
theorem measurable_haar1D (j : ℤ) (k : ℤ) (signature : Bool) :
    Measurable (haar1D j k signature) := by
  unfold haar1D
  exact measurable_const.mul
    ((measurable_haarAtom1D signature).comp (by fun_prop))

theorem integrable_haarFather1D_affine (j k : ℤ) :
    Integrable (fun x => haarFather1D (dyadicPower j * x - k))
      volume := by
  exact (integrable_haarFather1D.comp_add_right (-k)).comp_mul_left' (dyadicPower_ne_zero j)

theorem haar1D_sq (j k : ℤ) (signature : Bool) (x : ℝ) :
    haar1D j k signature x ^ 2 =
      dyadicPower j * haarFather1D (dyadicPower j * x - k) := by
  unfold haar1D
  rw [mul_pow, haarAtom1D_sq, haarScaleFactor_sq]

theorem integrable_haar1D_sq (j k : ℤ) (signature : Bool) :
    Integrable (haar1D j k signature · ^ (2 : Nat))
      volume := by
  refine ((integrable_haarFather1D_affine j k).const_mul (dyadicPower j)).congr
    (ae_of_all _ ?_)
  intro x
  exact (haar1D_sq j k signature x).symm

theorem memLp_haar1D (j k : ℤ) (signature : Bool) :
    MemLp (haar1D j k signature) 2 volume := by
  rw [memLp_two_iff_integrable_sq]
  · exact integrable_haar1D_sq j k signature
  · fun_prop

/-- The one-dimensional Haar packet as an `L²` vector. -/
def haar1DLp (j k : ℤ) (signature : Bool) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_haar1D j k signature).toLp (haar1D j k signature)

theorem haar1D_mul_haar1D_same_scale_cell (j k : ℤ)
    (signature₁ signature₂ : Bool) (x : ℝ) :
    haar1D j k signature₁ x * haar1D j k signature₂ x =
      dyadicPower j *
        (haarAtom1D signature₁ (dyadicPower j * x - k) *
          haarAtom1D signature₂ (dyadicPower j * x - k)) := by
  unfold haar1D
  rw [← haarScaleFactor_sq]
  ring

theorem integral_haar1D_mul_haar1D_same_scale_cell (j k : ℤ)
    (signature₁ signature₂ : Bool) :
    ∫ x : ℝ, haar1D j k signature₁ x * haar1D j k signature₂ x ∂volume =
      if signature₁ = signature₂ then 1 else 0 := by
  let f : ℝ → ℝ := fun y => haarAtom1D signature₁ y * haarAtom1D signature₂ y
  calc
    ∫ x : ℝ, haar1D j k signature₁ x * haar1D j k signature₂ x ∂volume =
        ∫ x : ℝ, dyadicPower j * f (dyadicPower j * x - k) ∂volume := by
          refine integral_congr_ae (ae_of_all _ ?_)
          intro x
          change haar1D j k signature₁ x * haar1D j k signature₂ x =
            _ * _
          rw [haar1D_mul_haar1D_same_scale_cell]
    _ = dyadicPower j *
        ∫ x : ℝ, f (dyadicPower j * x - k) ∂volume := by
          rw [integral_const_mul]
    _ = if signature₁ = signature₂ then 1 else 0 := by
          conv_lhs => arg 2; equals (dyadicPower j)⁻¹ * ∫ y : ℝ, f y ∂volume =>
            simpa [sub_eq_add_neg, abs_of_pos (inv_pos.mpr (dyadicPower_pos j)), f] using integral_comp_mul_add_volume
             
              (dyadicPower_ne_zero j) f
              (integrable_haarAtom1D_mul_haarAtom1D signature₁ signature₂)
          rw [integral_haarAtom1D_mul_haarAtom1D signature₁ signature₂]
          by_cases hsig : signature₁ = signature₂
          · simp [hsig, mul_inv_cancel₀ (dyadicPower_ne_zero j)]
          · simp [hsig]

/-- One-dimensional Haar atoms at the same scale but in distinct cells are orthogonal. -/
theorem integral_haar1D_mul_haar1D_same_scale_cell_ne (j k₁ k₂ : ℤ)
    (signature₁ signature₂ : Bool) (hk : k₁ ≠ k₂) :
    ∫ x : ℝ, haar1D j k₁ signature₁ x * haar1D j k₂ signature₂ x ∂volume = 0 := by
  trans ∫ x : ℝ, 0 ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro x
    /- One-dimensional Haar atoms at the same scale but in distinct cells have pointwise-zero
product. -/
    unfold haar1D
    let a₁ := haarAtom1D signature₁ (dyadicPower j * x - (k₁ : ℝ))
    let a₂ := haarAtom1D signature₂ (dyadicPower j * x - (k₂ : ℝ))
    /- Haar atoms in distinct integer cells have pointwise-zero product. -/
    have hprod :
        haarAtom1D signature₁ ((dyadicPower j * x) - k₁) *
          haarAtom1D signature₂ ((dyadicPower j * x) - k₂) = 0 := by
      by_cases h₁ : (dyadicPower j * x) - k₁ ∈ Set.Ico 0 1
      · by_cases h₂ : (dyadicPower j * x) - k₂ ∈ Set.Ico 0 1
        · exact False.elim (not_both_mem_Ico_sub_int hk ⟨h₁, h₂⟩)
        · rw [haarAtom1D_eq_zero_of_notMem_Ico signature₂ h₂, mul_zero]
      · rw [haarAtom1D_eq_zero_of_notMem_Ico signature₁ h₁, zero_mul]
    grind
  simp

/-- Same-scale one-dimensional Haar inner products reduce to equality of cells and signatures. -/
theorem integral_haar1D_mul_haar1D_same_scale (j k₁ k₂ : ℤ)
    (signature₁ signature₂ : Bool) :
    ∫ x : ℝ, haar1D j k₁ signature₁ x * haar1D j k₂ signature₂ x ∂volume =
      if k₁ = k₂ then if signature₁ = signature₂ then 1 else 0 else 0 := by
  by_cases hk : k₁ = k₂
  · subst k₂
    simpa using integral_haar1D_mul_haar1D_same_scale_cell j k₁ signature₁ signature₂
  · exact ite_eq_right hk ▸ integral_haar1D_mul_haar1D_same_scale_cell_ne j k₁ k₂
      signature₁ signature₂ hk

theorem haar1D_left_child_arg (j k : ℤ) (x : ℝ) :
    dyadicPower (j + 1) * x - 2 * k =
      2 * (dyadicPower j * x - k) := by
  rw [dyadicPower_add_one]
  ring

theorem haar1D_right_child_arg (j k : ℤ) (x : ℝ) :
    dyadicPower (j + 1) * x - (2 * k + 1) =
      2 * (dyadicPower j * x - k) - 1 := by
  rw [dyadicPower_add_one]
  ring

/-- The normalized father packet is the normalized sum of its two next-scale father children. -/
theorem haar1D_father_refine (j k : ℤ) (x : ℝ) :
    haar1D j k false x =
      (Real.sqrt 2)⁻¹ *
        (haar1D (j + 1) (2 * k) false x +
          haar1D (j + 1) (2 * k + 1) false x) := by
  unfold haar1D
  simp [haarAtom1D]
  rw [haar1D_left_child_arg, haar1D_right_child_arg,
    haarFather1D_refine (dyadicPower j * x - (k : ℝ)), haarScaleFactor_add_one]
  field_simp

/-- The normalized mother packet is the normalized difference of the two next-scale father
children. -/
theorem haar1D_mother_refine (j k : ℤ) (x : ℝ) :
    haar1D j k true x =
      (Real.sqrt 2)⁻¹ *
        (haar1D (j + 1) (2 * k) false x -
          haar1D (j + 1) (2 * k + 1) false x) := by
  unfold haar1D
  simp [haarAtom1D]
  rw [haar1D_left_child_arg, haar1D_right_child_arg,
    haarMother1D_refine (dyadicPower j * x - (k : ℝ)), haarScaleFactor_add_one]
  field_simp

theorem haar1D_left_child_father_refine_pointwise (j k : ℤ) (x : ℝ) :
    haar1D (j + 1) (2 * k) false x =
      (Real.sqrt 2)⁻¹ * (haar1D j k false x + haar1D j k true x) := by
  let L := haar1D (j + 1) (2 * k) false x
  let R := haar1D (j + 1) (2 * k + 1) false x
  let F := haar1D j k false x
  let M := haar1D j k true x
  have hm : M = (Real.sqrt 2)⁻¹ * (L - R) := by
    exact haar1D_mother_refine j k x
  rw [show haar1D j k false x = F from rfl, show F = (Real.sqrt 2)⁻¹ * (L + R) by
    exact haar1D_father_refine j k x,
    show haar1D j k true x = M from rfl, hm]
  let c := (Real.sqrt 2)⁻¹
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  grind

theorem haar1D_right_child_father_refine_pointwise (j k : ℤ) (x : ℝ) :
    haar1D (j + 1) (2 * k + 1) false x =
      (Real.sqrt 2)⁻¹ * (haar1D j k false x - haar1D j k true x) := by
  let L := haar1D (j + 1) (2 * k) false x
  let R := haar1D (j + 1) (2 * k + 1) false x
  let F := haar1D j k false x
  let M := haar1D j k true x
  have hm : M = (Real.sqrt 2)⁻¹ * (L - R) := by
    exact haar1D_mother_refine j k x
  rw [show haar1D j k false x = F from rfl, show F = (Real.sqrt 2)⁻¹ * (L + R) by
    exact haar1D_father_refine j k x,
    show haar1D j k true x = M from rfl, hm]
  let c := (Real.sqrt 2)⁻¹
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  grind

theorem haar1D_child_father_refine_bool (j k : ℤ) (side : Bool) (x : ℝ) :
    haar1D (j + 1) (2 * k + if side then 1 else 0) false x =
      ∑ signature : Bool,
        ((Real.sqrt 2)⁻¹ * (if side && signature then (-1) else 1)) *
          haar1D j k signature x := by
  cases side
  · conv_lhs => arg 2; simp
    simp [haar1D_left_child_father_refine_pointwise]
    ring
  · conv_lhs => arg 2; simp
    simp [haar1D_right_child_father_refine_pointwise]
    ring

/-- The father refinement identity as an equality in `L²(R)`. -/
theorem haar1DLp_father_refine (j k : ℤ) :
    haar1DLp j k false =
      (Real.sqrt 2)⁻¹ •
        (haar1DLp (j + 1) (2 * k) false +
          haar1DLp (j + 1) (2 * k + 1) false) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_haar1D j k false).coeFn_toLp,
    Lp.coeFn_smul (c := (Real.sqrt 2)⁻¹)
      (haar1DLp (j + 1) ((2 : ℤ) * k) false +
        haar1DLp (j + 1) ((2 : ℤ) * k + 1) false),
    Lp.coeFn_add (haar1DLp (j + 1) ((2 : ℤ) * k) false)
      _,
    (memLp_haar1D _ _ false).coeFn_toLp,
    (memLp_haar1D _ _ false).coeFn_toLp] with
    x hx hsmul hadd hleft hright
  erw [hx, hsmul]
  change _ =
    (Real.sqrt 2)⁻¹ *
      (haar1DLp (j + 1) (2 * k) false +
        haar1DLp (j + 1) (2 * k + 1) false) x
  rw [hadd]
  change _ =
    _ *
      (((memLp_haar1D _ _ false).toLp
          (haar1D (j + 1) (2 * k) false)) x +
        ((memLp_haar1D _ _ false).toLp
          (haar1D (j + 1) (2 * k + 1) false)) x)
  rw [hleft, hright]
  exact haar1D_father_refine j k x

/-- The mother refinement identity as an equality in `L²(R)`. -/
theorem haar1DLp_mother_refine (j k : ℤ) :
    haar1DLp j k true =
      (Real.sqrt 2)⁻¹ •
        (haar1DLp (j + 1) (2 * k) false -
          haar1DLp (j + 1) (2 * k + 1) false) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_haar1D j k true).coeFn_toLp,
    Lp.coeFn_smul (c := (Real.sqrt 2)⁻¹)
      (haar1DLp (j + 1) ((2 : ℤ) * k) false -
        haar1DLp (j + 1) ((2 : ℤ) * k + 1) false),
    Lp.coeFn_sub (haar1DLp (j + 1) ((2 : ℤ) * k) false)
      _,
    (memLp_haar1D _ _ false).coeFn_toLp,
    (memLp_haar1D _ _ false).coeFn_toLp] with
    x hx hsmul hsub hleft hright
  erw [hx, hsmul]
  change _ =
    (Real.sqrt 2)⁻¹ *
      (haar1DLp (j + 1) (2 * k) false -
        haar1DLp (j + 1) (2 * k + 1) false) x
  rw [hsub]
  change _ =
    _ *
      (((memLp_haar1D _ _ false).toLp
          (haar1D (j + 1) (2 * k) false)) x -
        ((memLp_haar1D _ _ false).toLp
          (haar1D (j + 1) (2 * k + 1) false)) x)
  rw [hleft, hright]
  exact haar1D_mother_refine j k x

/-- A normalized mother Haar atom is orthogonal to the left mother atom at the next dyadic scale. -/
theorem integral_haar1D_mul_left_child_mother (j k : ℤ) :
    ∫ x : ℝ, haar1D j k true x * haar1D (j + 1) (2 * k) true x ∂volume = 0 := by
  let f : ℝ → ℝ := fun y => haarMother1D y * haarMother1D (2 * y)
  have hbase := integral_haarMother1D_mul_left_child
  have haffine :
      ∫ x : ℝ, f (dyadicPower j * x - k) ∂volume =
        (dyadicPower j)⁻¹ * ∫ y : ℝ, f y ∂volume := by
    simpa [sub_eq_add_neg, abs_of_pos (inv_pos.mpr (dyadicPower_pos j)), f] using integral_comp_mul_add_volume
     
      (dyadicPower_ne_zero j) f integrable_haarMother1D_mul_left_child
  trans ∫ x : ℝ, (haarScaleFactor j * haarScaleFactor (j + 1)) *
    f (dyadicPower j * x - k) ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro x
    unfold haar1D f
    simp [haarAtom1D, haar1D_left_child_arg]
    ring
  rw [integral_const_mul]
  grind

/-- A normalized mother Haar atom is orthogonal to the right mother atom at the next dyadic scale. -/
theorem integral_haar1D_mul_right_child_mother (j k : ℤ) :
    ∫ x : ℝ, haar1D j k true x * haar1D (j + 1) (2 * k + 1) true x ∂volume = 0 := by
  let f : ℝ → ℝ := fun y => haarMother1D y * haarMother1D (2 * y - 1)
  have hbase := integral_haarMother1D_mul_right_child
  have haffine :
      ∫ x : ℝ, f (dyadicPower j * x - k) ∂volume =
        (dyadicPower j)⁻¹ * ∫ y : ℝ, f y ∂volume := by
    simpa [sub_eq_add_neg, abs_of_pos (inv_pos.mpr (dyadicPower_pos j)), f] using integral_comp_mul_add_volume
     
      (dyadicPower_ne_zero j) f integrable_haarMother1D_mul_right_child
  trans ∫ x : ℝ, (haarScaleFactor j * haarScaleFactor (j + 1)) *
    f (dyadicPower j * x - k) ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro x
    unfold haar1D f
    simp [haarAtom1D, haar1D_right_child_arg]
    ring
  rw [integral_const_mul]
  grind

theorem integral_haar1D_mul_left_child_mother_any_signature (j k : ℤ) (signature : Bool) :
    ∫ x : ℝ, haar1D j k signature x * haar1D (j + 1) (2 * k) true x ∂volume = 0 := by
  cases signature
  · let f : ℝ → ℝ := fun y => haarFather1D y * haarMother1D (2 * y)
    have hbase := integral_haarFather1D_mul_left_child_mother
    have haffine :
        ∫ x : ℝ, f (dyadicPower j * x - k) ∂volume =
          (dyadicPower j)⁻¹ * ∫ y : ℝ, f y ∂volume := by
      simpa [sub_eq_add_neg, abs_of_pos (inv_pos.mpr (dyadicPower_pos j)), f] using integral_comp_mul_add_volume
       
        (dyadicPower_ne_zero j) f integrable_haarFather1D_mul_left_child_mother
    trans ∫ x : ℝ, (haarScaleFactor j * haarScaleFactor (j + 1)) *
      f (dyadicPower j * x - k) ∂volume
    · refine integral_congr_ae (ae_of_all _ ?_)
      intro x
      unfold haar1D f
      simp [haarAtom1D, haar1D_left_child_arg]
      ring
    rw [integral_const_mul]
    grind
  · exact integral_haar1D_mul_left_child_mother j k

theorem integral_haar1D_mul_right_child_mother_any_signature (j k : ℤ) (signature : Bool) :
    ∫ x : ℝ, haar1D j k signature x * haar1D (j + 1) (2 * k + 1) true x ∂volume = 0 := by
  cases signature
  · let f : ℝ → ℝ := fun y => haarFather1D y * haarMother1D (2 * y - 1)
    have hbase := integral_haarFather1D_mul_right_child_mother
    have haffine :
        ∫ x : ℝ, f (dyadicPower j * x - k) ∂volume =
          (dyadicPower j)⁻¹ * ∫ y : ℝ, f y ∂volume := by
      simpa [sub_eq_add_neg, abs_of_pos (inv_pos.mpr (dyadicPower_pos j)), f] using integral_comp_mul_add_volume
       
        (dyadicPower_ne_zero j) f integrable_haarFather1D_mul_right_child_mother
    trans ∫ x : ℝ, (haarScaleFactor j * haarScaleFactor (j + 1)) *
      f (dyadicPower j * x - k) ∂volume
    · refine integral_congr_ae (ae_of_all _ ?_)
      intro x
      unfold haar1D f
      simp [haarAtom1D, haar1D_right_child_arg]
      ring
    rw [integral_const_mul]
    grind
  · exact integral_haar1D_mul_right_child_mother j k

theorem int_eq_zero_or_one_of_mem_Ico {y : ℝ} {n : ℤ}
    (hy : y ∈ Set.Ico 0 1)
    (hz : 2 * y - n ∈ Set.Ico 0 1) :
    n = 0 ∨ n = 1 := by
  have hnlt_two_real : (n : ℝ) < 2 := by
    grind
  have hneg_one_lt_real : (-1 : ℝ) < n := by
    grind
  have hnlt_two : n < 2 := by exact_mod_cast hnlt_two_real
  have hneg_one_lt : (-1) < n := by exact_mod_cast hneg_one_lt_real
  omega

/-- A next-scale dyadic child intersects a parent cell only for the two child cell labels. -/
theorem adjacent_child_overlap_cells {y : ℝ} {k l : ℤ}
    (hy : y ∈ Set.Ico 0 1)
    (hz : 2 * y + 2 * k - l ∈ Set.Ico 0 1) :
    l = 2 * k ∨ l = 2 * k + 1 := by
  have hz' : 2 * y - (l - 2 * k : ℤ) ∈ Set.Ico 0 1 := by
    convert hz using 1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have h := int_eq_zero_or_one_of_mem_Ico hy hz'
  omega

theorem integral_haar1D_mul_adjacent_child_mother_ne (j k l : ℤ)
    (signature : Bool) (hl0 : l ≠ 2 * k) (hl1 : l ≠ 2 * k + 1) :
    ∫ x : ℝ, haar1D j k signature x * haar1D (j + 1) l true x ∂volume = 0 := by
  trans ∫ x : ℝ, 0 ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro x
    /- If an adjacent-scale child is not one of the two children of the parent cell, the 1D product is
pointwise zero. -/
    change _ * _ = 0
    by_cases hparent : dyadicPower j * x - k ∈ Set.Ico 0 1
    · by_cases hchild : dyadicPower (j + 1) * x - l ∈ Set.Ico 0 1
      · have hoverlap := adjacent_child_overlap_cells (k := k) (l := l) hparent (by
          convert hchild using 1
          rw [dyadicPower_add_one]
          ring)
        grind
      · conv_lhs => rhs; unfold haar1D; rw [haarAtom1D_eq_zero_of_notMem_Ico true hchild, mul_zero]
        rw [mul_zero]
    · conv_lhs => arg 1; equals 0 =>
        unfold haar1D
        rw [haarAtom1D_eq_zero_of_notMem_Ico signature hparent, mul_zero]
      rw [zero_mul]
  simp

/-- The one-dimensional father space at scale `j`, spanned by all father translates. -/
def haar1DFatherSubmodule (j : ℤ) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  Submodule.span ℝ (Set.range fun k : ℤ => haar1DLp j k false)

theorem haar1DLp_father_mem_fatherSubmodule (j k : ℤ) :
    haar1DLp j k false ∈ haar1DFatherSubmodule j := Submodule.subset_span ⟨k, rfl⟩

theorem inner_haar1DLp_eq_integral (j₁ k₁ : ℤ) (signature₁ : Bool)
    (j₂ k₂ : ℤ) (signature₂ : Bool) :
    ⟪haar1DLp j₁ k₁ signature₁, haar1DLp j₂ k₂ signature₂⟫_ℝ =
      ∫ x : ℝ, haar1D j₁ k₁ signature₁ x * haar1D j₂ k₂ signature₂ x ∂volume := by
  rw [haar1DLp, haar1DLp, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haar1D j₁ k₁ signature₁).coeFn_toLp,
    (memLp_haar1D j₂ k₂ signature₂).coeFn_toLp] with x hx₁ hx₂
  simp [hx₁, hx₂, mul_comm]

theorem haar1DLp_mem_fatherSubmodule_succ (j k : ℤ) (signature : Bool) :
    haar1DLp j k signature ∈ haar1DFatherSubmodule (j + 1) := by
  cases signature
  · rw [haar1DLp_father_refine]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact haar1DLp_father_mem_fatherSubmodule _ _
    · exact haar1DLp_father_mem_fatherSubmodule _ _
  · rw [haar1DLp_mother_refine]
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact haar1DLp_father_mem_fatherSubmodule _ _
    · exact haar1DLp_father_mem_fatherSubmodule _ _

theorem haar1DFatherSubmodule_le_succ (j : ℤ) :
    haar1DFatherSubmodule j ≤ haar1DFatherSubmodule (j + 1) := by
  rw [haar1DFatherSubmodule, haar1DFatherSubmodule]
  refine Submodule.span_le.2 ?_
  intro v hv
  rcases hv with ⟨k, rfl⟩
  exact haar1DLp_mem_fatherSubmodule_succ j k false

theorem inner_haar1DLp_adjacent_child_mother (j k l : ℤ) (signature : Bool) :
    ⟪haar1DLp j k signature, haar1DLp (j + 1) l true⟫_ℝ = 0 := by
  rw [inner_haar1DLp_eq_integral]
  by_cases hl0 : l = 2 * k
  · subst l
    exact integral_haar1D_mul_left_child_mother_any_signature j k signature
  · by_cases hl1 : l = 2 * k + 1
    · subst l
      exact integral_haar1D_mul_right_child_mother_any_signature j k signature
    · exact integral_haar1D_mul_adjacent_child_mother_ne j k l signature hl0 hl1

theorem inner_haar1DFatherSubmodule_adjacent_mother (j l : ℤ)
    {v : Lp ℝ 2 (volume : Measure ℝ)} (hv : v ∈ haar1DFatherSubmodule j) :
    ⟪v, haar1DLp (j + 1) l true⟫_ℝ = 0 := by
  rw [haar1DFatherSubmodule] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
      rcases hv with ⟨k, rfl⟩
      exact inner_haar1DLp_adjacent_child_mother j k l false
  | zero =>
      simp
  | add x y _ _ hx hy =>
      rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
      rw [inner_smul_left, hx, mul_zero]

theorem haar1DFatherSubmodule_le_add_nat (j : ℤ) (n : ℕ) :
    haar1DFatherSubmodule j ≤ haar1DFatherSubmodule (j + n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      intro v hv
      simpa [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_assoc] using haar1DFatherSubmodule_le_succ (j + n) (ih hv)

theorem integral_haar1D_mul_finer_mother_nat_succ (j k l : ℤ)
    (signature : Bool) (n : ℕ) :
    ∫ x : ℝ,
      haar1D j k signature x *
        haar1D (j + (n + 1 : ℤ)) l true x ∂volume = 0 := by
  have inner_haar1DLp_finer_mother_nat_succ :
      ⟪haar1DLp j k signature,
        haar1DLp (j + (n + 1 : ℤ)) l true⟫_ℝ = 0 := by
    cases n with
    | zero =>
        exact inner_haar1DLp_adjacent_child_mother j k l signature
    | succ n =>
        have h :=
          inner_haar1DFatherSubmodule_adjacent_mother
          _ l
          (by
              simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_assoc,
                add_comm, add_left_comm] using haar1DFatherSubmodule_le_add_nat (j + 1) n (haar1DLp_mem_fatherSubmodule_succ j k signature))
        grind
  simpa [inner_haar1DLp_eq_integral] using inner_haar1DLp_finer_mother_nat_succ

end GaussianFields

namespace GaussianFields

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-!
# GaussianFields.WhiteNoise/GaussianSequence

Port of the corresponding GaussianFields source module.
-/

/-- The concrete sample space for a family of independent Gaussian coefficients. -/
abbrev GaussianSequenceSpace (ι : Type*) :=
  ι → ℝ

/-- The standard centered real Gaussian law. -/
def standardGaussianReal : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)

instance instIsProbabilityMeasure_standardGaussianReal :
    IsProbabilityMeasure standardGaussianReal := by
  rw [standardGaussianReal]
  infer_instance

/-- The product law of independent standard centered real Gaussian coefficients. -/
def gaussianSequenceMeasure (ι : Type*) :
    Measure (GaussianSequenceSpace ι) :=
  Measure.infinitePi fun _ : ι => standardGaussianReal

instance instIsProbabilityMeasure_gaussianSequenceMeasure (ι : Type*) :
    IsProbabilityMeasure (gaussianSequenceMeasure ι) := by
  rw [gaussianSequenceMeasure]
  infer_instance

/-- The `i`-th Gaussian coordinate. -/
def gaussianCoordinate {ι : Type*} (i : ι) : GaussianSequenceSpace ι → ℝ :=
  fun ω => ω i

@[fun_prop]
theorem measurable_gaussianCoordinate {ι : Type*} (i : ι) :
    Measurable (gaussianCoordinate i) := by
  change Measurable (fun ω : GaussianSequenceSpace ι => ω i)
  exact measurable_pi_apply i

theorem aemeasurable_gaussianCoordinate {ι : Type*} (i : ι) :
    AEMeasurable (gaussianCoordinate i) (gaussianSequenceMeasure ι) :=
  (measurable_gaussianCoordinate i).aemeasurable

/-- Each coordinate has the standard Gaussian law. -/
theorem gaussianCoordinate_hasLaw {ι : Type*} (i : ι) :
    HasLaw (gaussianCoordinate i) standardGaussianReal (gaussianSequenceMeasure ι) := MeasurePreserving.hasLaw
    (measurePreserving_eval_infinitePi _ i)

/-- A coordinate under the product law is identically distributed with the identity under the
standard Gaussian law. -/
theorem identDistrib_gaussianCoordinate_id {ι : Type*} (i : ι) :
    IdentDistrib (gaussianCoordinate i) id (gaussianSequenceMeasure ι) standardGaussianReal where
  aemeasurable_fst := aemeasurable_gaussianCoordinate i
  aemeasurable_snd := aemeasurable_id'
  map_eq := by
    exact (gaussianCoordinate_hasLaw i).map_eq ▸ Measure.map_id.symm

/-- Gaussian coordinates have all finite moments; in particular they are in `L^2`. -/
theorem memLp_gaussianCoordinate {ι : Type*} (i : ι) :
    MemLp (gaussianCoordinate i) 2 (gaussianSequenceMeasure ι) := (identDistrib_gaussianCoordinate_id i).symm.memLp_snd
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))

/-- Coordinate means are zero. -/
theorem integral_gaussianCoordinate {ι : Type*} (i : ι) :
    ∫ ω, gaussianCoordinate i ω ∂gaussianSequenceMeasure ι = 0 := by
  refine Eq.trans (gaussianCoordinate_hasLaw i).integral_eq ?_
  simp [standardGaussianReal]

/-- A deterministic multiple of one Gaussian coordinate is Gaussian. -/
theorem map_const_mul_gaussianCoordinate {ι : Type*} (i : ι) (c : ℝ) :
    Measure.map (c * gaussianCoordinate i ·) (gaussianSequenceMeasure ι) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (c ^ 2)) := by
  change Measure.map ((c * ·) ∘ gaussianCoordinate i)
      _ =
    _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (by
      fun_prop) (aemeasurable_gaussianCoordinate i)]
  rw [(gaussianCoordinate_hasLaw i).map_eq, standardGaussianReal,
    ProbabilityTheory.gaussianReal_map_const_mul]
  congr
  · ring
  · apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (sq_nonneg c)]

/-- The coordinate process is independent. -/
theorem iIndepFun_gaussianCoordinate {ι : Type*} :
    iIndepFun gaussianCoordinate (gaussianSequenceMeasure ι) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by
    fun_prop)]
  change Measure.map id _ =
    _
  rw [Measure.map_id, gaussianSequenceMeasure]
  congr
  funext i
  exact ((measurePreserving_eval_infinitePi (fun _ => standardGaussianReal) i).map_eq).symm

/-- Distinct Gaussian coordinates are uncorrelated. -/
theorem covariance_gaussianCoordinate_eq_zero {ι : Type*} {i j : ι} (hij : i ≠ j) :
    cov[gaussianCoordinate i, gaussianCoordinate j; gaussianSequenceMeasure ι] = 0 :=
  (iIndepFun_gaussianCoordinate.indepFun hij).covariance_eq_zero
    (memLp_gaussianCoordinate i) (memLp_gaussianCoordinate j)

/-- The covariance of a Gaussian coordinate with itself is one. -/
theorem covariance_gaussianCoordinate_self {ι : Type*} (i : ι) :
    cov[gaussianCoordinate i, gaussianCoordinate i; gaussianSequenceMeasure ι] = 1 := by
  rw [covariance_self (aemeasurable_gaussianCoordinate i)]
  refine Eq.trans (gaussianCoordinate_hasLaw i).variance_eq ?_
  simp [standardGaussianReal]

/-- A finite linear combination of Gaussian coordinates. -/
def gaussianLinearCombination {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    GaussianSequenceSpace ι → ℝ :=
  fun ω => ∑ i ∈ s, a i * gaussianCoordinate i ω

@[simp]
theorem gaussianLinearCombination_apply {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ω : GaussianSequenceSpace ι) :
    gaussianLinearCombination s a ω = ∑ i ∈ s, a i * gaussianCoordinate i ω :=
  rfl

@[fun_prop]
theorem measurable_gaussianLinearCombination {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    Measurable (gaussianLinearCombination s a) := by
  unfold gaussianLinearCombination
  fun_prop

/-- A coordinate outside a finite set is independent of every finite linear combination over that
set. -/
theorem indepFun_gaussianCoordinate_gaussianLinearCombination {ι : Type*} [DecidableEq ι]
    {i : ι} {s : Finset ι} (his : i ∉ s) (a : ι → ℝ) :
    gaussianCoordinate i ⟂ᵢ[gaussianSequenceMeasure ι] gaussianLinearCombination s a := by
  let S : Finset ι := {i}
  have hcomp := (iIndepFun_gaussianCoordinate.indepFun_finset S s (by
    rw [Finset.disjoint_left]
    intro j hj hjs
    have hji : j = i := by simpa [S] using hj
    exact his (hji ▸ hjs))
    measurable_gaussianCoordinate).comp (by
    change Measurable (fun x : (j : S) → ℝ => x ⟨i, by simp [S]⟩)
    exact measurable_pi_apply _) (by
    change Measurable (fun x : (j : s) → ℝ => ∑ j : s, a j * x j)
    fun_prop)
  refine hcomp.congr ?_ ?_
  · filter_upwards with ω
    rfl
  · filter_upwards with ω
    change (∑ j : s, a j * ω j) = ∑ x ∈ s, a x * ω x
    simp [← Finset.sum_attach s (fun x => a x * ω x)]

/-- The finite variance parameter associated with a deterministic coefficient family. -/
def gaussianLinearCombinationVariance {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ℝ≥0 :=
  ∑ i ∈ s, Real.toNNReal ((a i) ^ (2 : Nat))

/-- Every finite Gaussian linear combination is a centered Gaussian with variance equal to the
finite square sum of its coefficients. -/
theorem map_gaussianLinearCombination_eq_gaussianReal {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) :
    Measure.map (gaussianLinearCombination s a) (gaussianSequenceMeasure ι) =
      ProbabilityTheory.gaussianReal 0 (gaussianLinearCombinationVariance s a) := by
  induction s using Finset.induction with
  | empty =>
      unfold GaussianFields.gaussianLinearCombinationVariance GaussianFields.gaussianLinearCombination
      simp
  | insert i s his ih =>
      have hsum :=
        ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
          (by
            simpa [Function.comp_def] using (indepFun_gaussianCoordinate_gaussianLinearCombination his a).comp
              (by fun_prop : Measurable (fun x : ℝ => a i * x)) measurable_id) ⟨by fun_prop, map_const_mul_gaussianCoordinate i (a i)⟩ ⟨(measurable_gaussianLinearCombination s a).aemeasurable, ih⟩
      conv_lhs => lhs; equals (fun ω => a i * gaussianCoordinate i ω) + gaussianLinearCombination s a =>
        funext ω
        simp [gaussianLinearCombination, Finset.sum_insert, his]
      simpa [show gaussianLinearCombinationVariance (insert i s) a =
          Real.toNNReal ((a i) ^ (2 : Nat)) + gaussianLinearCombinationVariance s a by simp [gaussianLinearCombinationVariance, Finset.sum_insert, his]] using hsum

/-- The finite square-sum variance parameter as a real number. -/
theorem coe_gaussianLinearCombinationVariance {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    gaussianLinearCombinationVariance s a =
      ∑ i ∈ s, a i ^ 2 := by
  simp [gaussianLinearCombinationVariance, Real.coe_toNNReal _ (sq_nonneg _)]

end GaussianFields
