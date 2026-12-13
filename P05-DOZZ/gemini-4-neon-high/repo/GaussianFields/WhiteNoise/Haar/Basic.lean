/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import GaussianFields.Ambient.Euclidean

/-!
# GaussianFields Haar basic atoms
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace GaussianFields

/-- A dyadic Haar packet index in `R^d`: scale, cell, and a father/mother signature in each
coordinate. -/
structure HaarIndex (d : Nat) where
  scale : ℤ
  cell : Fin d → ℤ
  signature : Fin d → Bool
deriving DecidableEq

instance instCountable_haarIndex (d : Nat) : Countable (HaarIndex d) := by
  classical
  exact (show Function.Injective (fun idx : HaarIndex d => (idx.scale, idx.cell, idx.signature)) from
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl).countable

noncomputable instance instEncodable_haarIndex (d : Nat) : Encodable (HaarIndex d) :=
  Encodable.ofCountable (HaarIndex d)

/-- A nonzero tensor Haar signature: at least one coordinate uses the mother wavelet. -/
abbrev HaarWaveletSignature (d : Nat) :=
  { signature : Fin d → Bool // signature ≠ fun _ => false }

/-- A dyadic tensor-product Haar wavelet index in `R^d`. -/
structure HaarWaveletIndex (d : Nat) where
  scale : ℤ
  cell : Fin d → ℤ
  signature : HaarWaveletSignature d
deriving DecidableEq

instance instCountable_haarWaveletSignature (d : Nat) : Countable (HaarWaveletSignature d) :=
  inferInstance

instance instCountable_haarWaveletIndex (d : Nat) : Countable (HaarWaveletIndex d) := by
  classical
  exact (show Function.Injective (fun idx : HaarWaveletIndex d => (idx.scale, idx.cell, idx.signature)) from
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl).countable

noncomputable instance instEncodable_haarWaveletSignature (d : Nat) :
    Encodable (HaarWaveletSignature d) := Encodable.ofCountable _

noncomputable instance instEncodable_haarWaveletIndex (d : Nat) :
    Encodable (HaarWaveletIndex d) := Encodable.ofCountable _

/-- Forget the nonzero-signature proof and view a wavelet index as a raw Haar packet index. -/
@[expose]
def HaarWaveletIndex.toHaarIndex {d : Nat} (idx : HaarWaveletIndex d) : HaarIndex d where
  scale := idx.scale
  cell := idx.cell
  signature := idx.signature

theorem HaarWaveletIndex.toHaarIndex_injective {d : Nat} :
    Function.Injective (@HaarWaveletIndex.toHaarIndex d) := fun ⟨_, _, ⟨_, _⟩⟩ ⟨_, _, ⟨_, _⟩⟩ h => by
  simp only [HaarWaveletIndex.toHaarIndex, HaarIndex.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- The dyadic dilation `2^j`. -/
@[expose] noncomputable def dyadicPower (j : ℤ) : ℝ := (2 : ℝ) ^ j

theorem dyadicPower_pos (j : ℤ) : 0 < dyadicPower j := by unfold dyadicPower; positivity

theorem dyadicPower_ne_zero (j : ℤ) : dyadicPower j ≠ 0 := (dyadicPower_pos j).ne'

theorem dyadicPower_add_one (j : ℤ) : dyadicPower (j + 1) = 2 * dyadicPower j := by
  unfold dyadicPower; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

/-- The one-dimensional `L^2` normalization factor `2^(j/2)`. -/
@[expose] noncomputable def haarScaleFactor (j : ℤ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / 2)

theorem haarScaleFactor_pos (j : ℤ) : 0 < haarScaleFactor j := by unfold haarScaleFactor; positivity

theorem haarScaleFactor_sq (j : ℤ) : haarScaleFactor j ^ (2 : Nat) = dyadicPower j := by
  unfold haarScaleFactor dyadicPower
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    show (↑j / 2) * ((2 : ℕ) : ℝ) = (j : ℝ) by norm_num, Real.rpow_intCast]

theorem haarScaleFactor_add_one (j : ℤ) :
    haarScaleFactor (j + 1) = Real.sqrt 2 * haarScaleFactor j := by
  unfold haarScaleFactor
  rw [show (((j + 1 : ℤ) : ℝ) / 2) = (j : ℝ) / 2 + (1 / 2 : ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num : 0 < (2 : ℝ)), ← Real.sqrt_eq_rpow]; ring

/-- The one-dimensional Haar father function `1_[0,1)`. -/
@[expose] noncomputable def haarFather1D : ℝ → ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) 1) fun _ => (1 : ℝ)

/-- The one-dimensional Haar mother function `1_[0,1/2) - 1_[1/2,1)`. -/
@[expose] noncomputable def haarMother1D : ℝ → ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) -
    Set.indicator (Set.Ico (1 / 2 : ℝ) 1) fun _ => (1 : ℝ)

@[fun_prop] theorem measurable_haarFather1D : Measurable haarFather1D :=
  measurable_const.indicator measurableSet_Ico

@[fun_prop] theorem measurable_haarMother1D : Measurable haarMother1D :=
  (measurable_const.indicator measurableSet_Ico).sub (measurable_const.indicator measurableSet_Ico)

private lemma integrable_Ico_one (a b : ℝ) :
    Integrable (Set.indicator (Set.Ico a b) fun _ : ℝ => (1 : ℝ)) volume :=
  (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico

theorem integrable_haarFather1D : Integrable haarFather1D (volume : Measure ℝ) :=
  integrable_Ico_one 0 1

private lemma integrable_haarMother1D : Integrable haarMother1D (volume : Measure ℝ) :=
  (integrable_Ico_one 0 (1 / 2)).sub (integrable_Ico_one (1 / 2) 1)

private lemma haarMother1D_sq (x : ℝ) : haarMother1D x ^ (2 : Nat) = haarFather1D x := by
  simp only [haarMother1D, haarFather1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma haarFather1D_mul_haarMother1D (x : ℝ) :
    haarFather1D x * haarMother1D x = haarMother1D x := by
  simp only [haarMother1D, haarFather1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma integral_haarMother1D : ∫ x : ℝ, haarMother1D x ∂volume = 0 := by
  change ∫ x : ℝ, (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x -
      (Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂volume = 0
  rw [integral_sub (integrable_Ico_one 0 (1 / 2)) (integrable_Ico_one (1 / 2) 1),
    integral_indicator_const _ measurableSet_Ico, integral_indicator_const _ measurableSet_Ico]
  norm_num [MeasureTheory.measureReal_def, Real.volume_Ico]

/-- Change variables in the full-line Lebesgue integral under an affine map. -/
theorem integral_comp_mul_add_volume {a b : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ)
    (hf : Integrable f (volume : Measure ℝ)) :
    ∫ x : ℝ, f (a * x + b) ∂volume = |a⁻¹| * ∫ y : ℝ, f y ∂volume := by
  have hmap : Measure.map (fun x : ℝ => a * x + b) volume = ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
    calc Measure.map (fun x : ℝ => a * x + b) volume
        = Measure.map (fun y : ℝ => y + b) (Measure.map (fun x : ℝ => a * x) volume) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      _ = ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
          rw [Real.map_volume_mul_left ha, Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
  rw [← integral_map (by fun_prop) (by rw [hmap]; exact (hf.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable),
    hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- The father function is the sum of its two dyadic children. -/
theorem haarFather1D_refine (x : ℝ) :
    haarFather1D x = haarFather1D (2 * x) + haarFather1D (2 * x - 1) := by
  simp only [haarFather1D, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

/-- The mother function is the difference of the two next-scale father children. -/
theorem haarMother1D_refine (x : ℝ) :
    haarMother1D x = haarFather1D (2 * x) - haarFather1D (2 * x - 1) := by
  simp only [haarMother1D, haarFather1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma haarMother1D_mul_left_child (y : ℝ) :
    haarMother1D y * haarMother1D (2 * y) = haarMother1D (2 * y) := by
  simp only [haarMother1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma haarMother1D_mul_right_child (y : ℝ) :
    haarMother1D y * haarMother1D (2 * y - 1) = -haarMother1D (2 * y - 1) := by
  simp only [haarMother1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma haarFather1D_mul_left_child_mother (y : ℝ) :
    haarFather1D y * haarMother1D (2 * y) = haarMother1D (2 * y) := by
  simp only [haarFather1D, haarMother1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma haarFather1D_mul_right_child_mother (y : ℝ) :
    haarFather1D y * haarMother1D (2 * y - 1) = haarMother1D (2 * y - 1) := by
  simp only [haarFather1D, haarMother1D, Pi.sub_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> grind

private lemma integrable_mother_right : Integrable (fun y : ℝ => haarMother1D (2 * y - 1)) volume := by
  simpa [sub_eq_add_neg] using
    (integrable_haarMother1D.comp_add_right (-1)).comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)

theorem integrable_haarMother1D_mul_left_child :
    Integrable (fun y : ℝ => haarMother1D y * haarMother1D (2 * y)) (volume : Measure ℝ) :=
  (integrable_haarMother1D.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).congr
    (ae_of_all _ fun y => (haarMother1D_mul_left_child y).symm)

theorem integrable_haarMother1D_mul_right_child :
    Integrable (fun y : ℝ => haarMother1D y * haarMother1D (2 * y - 1)) (volume : Measure ℝ) :=
  integrable_mother_right.neg.congr (ae_of_all _ fun y => (haarMother1D_mul_right_child y).symm)

theorem integral_haarMother1D_mul_left_child :
    ∫ y : ℝ, haarMother1D y * haarMother1D (2 * y) ∂volume = 0 := by
  rw [integral_congr_ae (ae_of_all _ haarMother1D_mul_left_child)]
  simpa [integral_haarMother1D] using
    integral_comp_mul_add_volume (a := (2 : ℝ)) (b := 0) (by norm_num) haarMother1D integrable_haarMother1D

theorem integral_haarMother1D_mul_right_child :
    ∫ y : ℝ, haarMother1D y * haarMother1D (2 * y - 1) ∂volume = 0 := by
  rw [integral_congr_ae (ae_of_all _ haarMother1D_mul_right_child), integral_neg]
  have h := integral_comp_mul_add_volume (a := (2 : ℝ)) (b := -1) (by norm_num) haarMother1D integrable_haarMother1D
  simp only [← sub_eq_add_neg, integral_haarMother1D, mul_zero] at h; rw [h, neg_zero]

/-- Select the father or mother Haar function from a Boolean signature. -/
@[expose] noncomputable def haarAtom1D (signature : Bool) : ℝ → ℝ :=
  if signature then haarMother1D else haarFather1D

@[fun_prop] theorem measurable_haarAtom1D (signature : Bool) : Measurable (haarAtom1D signature) := by
  cases signature <;> simp [haarAtom1D, measurable_haarFather1D, measurable_haarMother1D]

theorem haarAtom1D_sq (signature : Bool) (x : ℝ) :
    haarAtom1D signature x ^ (2 : Nat) = haarFather1D x := by
  cases signature
  · simp only [haarAtom1D, Bool.false_eq_true, ↓reduceIte, haarFather1D, Set.indicator]
    split_ifs <;> norm_num
  · simp [haarAtom1D, haarMother1D_sq]

/-- A one-dimensional Haar atom is supported in `[0, 1)`. -/
theorem haarAtom1D_eq_zero_of_notMem_Ico (signature : Bool) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    haarAtom1D signature x = 0 := by
  have hf : haarFather1D x = 0 := by simp [haarFather1D, hx]
  have hsq : haarAtom1D signature x ^ (2 : Nat) = 0 := by rw [haarAtom1D_sq, hf]
  nlinarith [sq_nonneg (haarAtom1D signature x)]

theorem integrable_haarFather1D_mul_left_child_mother :
    Integrable (fun y : ℝ => haarFather1D y * haarMother1D (2 * y)) (volume : Measure ℝ) :=
  (integrable_haarMother1D.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).congr
    (ae_of_all _ fun y => (haarFather1D_mul_left_child_mother y).symm)

theorem integrable_haarFather1D_mul_right_child_mother :
    Integrable (fun y : ℝ => haarFather1D y * haarMother1D (2 * y - 1)) (volume : Measure ℝ) :=
  integrable_mother_right.congr (ae_of_all _ fun y => (haarFather1D_mul_right_child_mother y).symm)

theorem integral_haarFather1D_mul_left_child_mother :
    ∫ y : ℝ, haarFather1D y * haarMother1D (2 * y) ∂volume = 0 := by
  rw [integral_congr_ae (ae_of_all _ haarFather1D_mul_left_child_mother)]
  simpa [integral_haarMother1D] using
    integral_comp_mul_add_volume (a := (2 : ℝ)) (b := 0) (by norm_num) haarMother1D integrable_haarMother1D

theorem integral_haarFather1D_mul_right_child_mother :
    ∫ y : ℝ, haarFather1D y * haarMother1D (2 * y - 1) ∂volume = 0 := by
  rw [integral_congr_ae (ae_of_all _ haarFather1D_mul_right_child_mother)]
  have h := integral_comp_mul_add_volume (a := (2 : ℝ)) (b := -1) (by norm_num) haarMother1D integrable_haarMother1D
  simpa [← sub_eq_add_neg, integral_haarMother1D] using h

/-- Distinct integer translates of `[0,1)` are disjoint. -/
theorem not_both_mem_Ico_sub_int {z : ℝ} {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) :
    ¬ (z - (k₁ : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ z - (k₂ : ℝ) ∈ Set.Ico (0 : ℝ) 1) := by
  rintro ⟨h₁, h₂⟩
  rcases lt_or_gt_of_ne hk with h | h
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
    linarith [h₁.2, h₂.1]
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
    linarith [h₂.2, h₁.1]

/-- Haar atoms in distinct integer cells have pointwise-zero product. -/
theorem haarAtom1D_mul_eq_zero_of_cells_ne (signature₁ signature₂ : Bool)
    {z : ℝ} {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) :
    haarAtom1D signature₁ (z - (k₁ : ℝ)) * haarAtom1D signature₂ (z - (k₂ : ℝ)) = 0 := by
  by_cases h₁ : z - (k₁ : ℝ) ∈ Set.Ico (0 : ℝ) 1
  · by_cases h₂ : z - (k₂ : ℝ) ∈ Set.Ico (0 : ℝ) 1
    · exact (not_both_mem_Ico_sub_int hk ⟨h₁, h₂⟩).elim
    · rw [haarAtom1D_eq_zero_of_notMem_Ico signature₂ h₂, mul_zero]
  · rw [haarAtom1D_eq_zero_of_notMem_Ico signature₁ h₁, zero_mul]

theorem integral_haarAtom1D_mul_haarAtom1D (signature₁ signature₂ : Bool) :
    ∫ x : ℝ, haarAtom1D signature₁ x * haarAtom1D signature₂ x ∂volume =
      if signature₁ = signature₂ then 1 else 0 := by
  have hf1 : ∫ x : ℝ, haarFather1D x ∂volume = 1 := by
    rw [haarFather1D, integral_indicator_const _ measurableSet_Ico]
    simp [MeasureTheory.measureReal_def, Real.volume_Ico]
  cases signature₁ <;> cases signature₂
  · simpa [haarAtom1D] using
      (integral_congr_ae (ae_of_all _ fun x => by
        rw [← pow_two]; exact haarAtom1D_sq false x)).trans hf1
  · simpa [haarAtom1D] using
      (integral_congr_ae (ae_of_all _ haarFather1D_mul_haarMother1D)).trans integral_haarMother1D
  · simpa [haarAtom1D, mul_comm] using
      (integral_congr_ae (ae_of_all _ haarFather1D_mul_haarMother1D)).trans integral_haarMother1D
  · simpa [haarAtom1D] using
      (integral_congr_ae (ae_of_all _ fun x => by
        rw [← pow_two, haarMother1D_sq])).trans hf1

theorem integrable_haarAtom1D_mul_haarAtom1D (signature₁ signature₂ : Bool) :
    Integrable (fun x : ℝ => haarAtom1D signature₁ x * haarAtom1D signature₂ x) (volume : Measure ℝ) := by
  cases signature₁ <;> cases signature₂
  · exact integrable_haarFather1D.congr (ae_of_all _ fun x => by
      dsimp only [haarAtom1D]; rw [← pow_two]; exact (haarAtom1D_sq false x).symm)
  · exact integrable_haarMother1D.congr (ae_of_all _ fun x => by
      simp [haarAtom1D, haarFather1D_mul_haarMother1D])
  · exact integrable_haarMother1D.congr (ae_of_all _ fun x => by
      simp [haarAtom1D, mul_comm, haarFather1D_mul_haarMother1D])
  · exact integrable_haarFather1D.congr (ae_of_all _ fun x => by
      simp [haarAtom1D, ← pow_two, haarMother1D_sq])

end GaussianFields
