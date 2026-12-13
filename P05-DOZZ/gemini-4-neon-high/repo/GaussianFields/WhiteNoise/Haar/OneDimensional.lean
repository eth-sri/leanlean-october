/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.WhiteNoise.Haar.Basic

/-!
# GaussianFields Haar one dimensional refinements
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace GaussianFields

/-- The normalized one-dimensional Haar packet at scale `j`, cell `k`, and signature `signature`. -/
@[expose]
noncomputable def haar1D (j : ℤ) (k : ℤ) (signature : Bool) : ℝ → ℝ :=
  fun x => haarScaleFactor j * haarAtom1D signature (dyadicPower j * x - (k : ℝ))

/-- The one-dimensional dyadic interval supporting the father packet at scale `j` and cell `k`. -/
@[expose]
def dyadicInterval (j k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) / dyadicPower j) (((k : ℝ) + 1) / dyadicPower j)

theorem mem_dyadicInterval_iff (j k : ℤ) (x : ℝ) :
    x ∈ dyadicInterval j k ↔ dyadicPower j * x - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  have ha : 0 < dyadicPower j := dyadicPower_pos j
  simp only [dyadicInterval, Set.mem_Ico, div_le_iff₀ ha, lt_div_iff₀ ha, mul_comm x]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurableSet_dyadicInterval (j k : ℤ) : MeasurableSet (dyadicInterval j k) :=
  measurableSet_Ico

theorem haar1D_father_eq_indicator_dyadicInterval (j k : ℤ) (x : ℝ) :
    haar1D j k false x =
      haarScaleFactor j * Set.indicator (dyadicInterval j k) (fun _ : ℝ => (1 : ℝ)) x := by
  unfold haar1D haarAtom1D haarFather1D
  by_cases hx : x ∈ dyadicInterval j k
  · simp [hx, (mem_dyadicInterval_iff j k x).1 hx]
  · simp [hx, mt (mem_dyadicInterval_iff j k x).2 hx]

@[fun_prop]
theorem measurable_haar1D (j k : ℤ) (signature : Bool) : Measurable (haar1D j k signature) :=
  measurable_const.mul ((measurable_haarAtom1D signature).comp (by fun_prop))

theorem integrable_haar1D_sq (j k : ℤ) (signature : Bool) :
    Integrable (fun x : ℝ => haar1D j k signature x ^ (2 : Nat)) (volume : Measure ℝ) := by
  have haff : Integrable (fun x : ℝ => haarFather1D (dyadicPower j * x - (k : ℝ))) volume := by
    simpa [sub_eq_add_neg] using
      (integrable_haarFather1D.comp_add_right (-(k : ℝ))).comp_mul_left' (dyadicPower_ne_zero j)
  refine (haff.const_mul (dyadicPower j)).congr (ae_of_all _ fun x => ?_)
  dsimp only [haar1D]; rw [mul_pow, haarAtom1D_sq, haarScaleFactor_sq]

/-- Same-scale one-dimensional Haar inner products reduce to equality of cells and signatures. -/
theorem integral_haar1D_mul_haar1D_same_scale (j k₁ k₂ : ℤ) (signature₁ signature₂ : Bool) :
    ∫ x : ℝ, haar1D j k₁ signature₁ x * haar1D j k₂ signature₂ x ∂volume =
      if k₁ = k₂ then if signature₁ = signature₂ then 1 else 0 else 0 := by
  by_cases hk : k₁ = k₂
  · subst k₂; rw [ite_eq_left rfl]
    set f : ℝ → ℝ := fun y => haarAtom1D signature₁ y * haarAtom1D signature₂ y
    have haff : ∫ x : ℝ, f (dyadicPower j * x - (k₁ : ℝ)) ∂volume = (dyadicPower j)⁻¹ * ∫ y : ℝ, f y ∂volume := by
      simpa [sub_eq_add_neg, abs_of_pos (inv_pos.2 (dyadicPower_pos j)), f] using
        integral_comp_mul_add_volume (a := dyadicPower j) (b := -(k₁ : ℝ)) (dyadicPower_ne_zero j) f
          (integrable_haarAtom1D_mul_haarAtom1D signature₁ signature₂)
    rw [integral_congr_ae (ae_of_all _ fun x => show haar1D j k₁ signature₁ x * haar1D j k₁ signature₂ x =
        dyadicPower j * f (dyadicPower j * x - (k₁ : ℝ)) by unfold haar1D f; rw [← haarScaleFactor_sq]; ring),
      integral_const_mul, haff, integral_haarAtom1D_mul_haarAtom1D]
    split_ifs <;> simp [mul_inv_cancel₀ (dyadicPower_ne_zero j)]
  · rw [ite_eq_right hk]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    dsimp only [haar1D, Pi.zero_apply]
    rw [show haarScaleFactor j * haarAtom1D signature₁ (dyadicPower j * x - k₁) *
        (haarScaleFactor j * haarAtom1D signature₂ (dyadicPower j * x - k₂)) =
        haarScaleFactor j * haarScaleFactor j *
          (haarAtom1D signature₁ (dyadicPower j * x - k₁) * haarAtom1D signature₂ (dyadicPower j * x - k₂)) by ring,
      haarAtom1D_mul_eq_zero_of_cells_ne signature₁ signature₂ hk, mul_zero]

private lemma haar1D_refine_eq (j k : ℤ) (sig : Bool) (x : ℝ) :
    haar1D j k sig x = (Real.sqrt 2)⁻¹ *
      (haar1D (j + 1) (2 * k) false x + (if sig then (-1 : ℝ) else 1) * haar1D (j + 1) (2 * k + 1) false x) := by
  have hl : dyadicPower (j + 1) * x - 2 * (k : ℝ) = 2 * (dyadicPower j * x - (k : ℝ)) := by
    rw [dyadicPower_add_one]; ring
  have hr : dyadicPower (j + 1) * x - (2 * (k : ℝ) + 1) = 2 * (dyadicPower j * x - (k : ℝ)) - 1 := by
    rw [dyadicPower_add_one]; ring
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  cases sig <;> (unfold haar1D; simp [haarAtom1D]; rw [hl, hr, haarScaleFactor_add_one])
  · rw [haarFather1D_refine]; field_simp [hsqrt]
  · rw [haarMother1D_refine]; field_simp [hsqrt]; ring

theorem haar1D_child_father_refine_bool (j k : ℤ) (side : Bool) (x : ℝ) :
    haar1D (j + 1) ((2 : ℤ) * k + if side then 1 else 0) false x =
      ∑ signature : Bool,
        ((Real.sqrt 2)⁻¹ * (if side && signature then (-1 : ℝ) else 1)) * haar1D j k signature x := by
  have hf := haar1D_refine_eq j k false x
  have hm := haar1D_refine_eq j k true x
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hf hm
  have h2 : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 2) = 1 := by
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]; rw [Real.sq_sqrt (by norm_num)]
  cases side
  · simp [hf, hm]; linear_combination -haar1D (j + 1) (2 * k) false x * h2
  · simp [hf, hm]; linear_combination -haar1D (j + 1) (2 * k + 1) false x * h2

theorem integral_haar1D_mul_finer_mother_nat_succ (j k l : ℤ) (signature : Bool) (n : ℕ) :
    ∫ x : ℝ, haar1D j k signature x * haar1D (j + ((n + 1 : ℕ) : ℤ)) l true x ∂volume = 0 := by
  have hmem (a b : ℤ) (s : Bool) : MemLp (haar1D a b s) 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq ((measurable_const.mul ((measurable_haarAtom1D s).comp (by fun_prop))).aestronglyMeasurable)).2
      (integrable_haar1D_sq a b s)
  have hprod (a b c d : ℤ) (s₁ s₂ : Bool) : Integrable (fun x => haar1D a b s₁ x * haar1D c d s₂ x) volume :=
    (hmem a b s₁).integrable_mul (hmem c d s₂)
  have hadj (j' k' l' : ℤ) (s : Bool) : ∫ x : ℝ, haar1D j' k' s x * haar1D (j' + 1) l' true x ∂volume = 0 := by
    have haff (f : ℝ → ℝ) (hf : Integrable f volume) (h0 : ∫ y, f y ∂volume = 0) :
        ∫ x : ℝ, f (dyadicPower j' * x - (k' : ℝ)) ∂volume = 0 := by
      have h := integral_comp_mul_add_volume (a := dyadicPower j') (b := -(k' : ℝ)) (dyadicPower_ne_zero j') f hf
      simpa [sub_eq_add_neg, h0] using h
    have hl : ∀ x, dyadicPower (j' + 1) * x - 2 * (k' : ℝ) = 2 * (dyadicPower j' * x - (k' : ℝ)) := fun x => by
      rw [dyadicPower_add_one]; ring
    have hr : ∀ x, dyadicPower (j' + 1) * x - (2 * (k' : ℝ) + 1) = 2 * (dyadicPower j' * x - (k' : ℝ)) - 1 := fun x => by
      rw [dyadicPower_add_one]; ring
    by_cases hl0 : l' = 2 * k'
    · subst hl0
      cases s
      · rw [integral_congr_ae (ae_of_all _ fun x => show haar1D j' k' false x * haar1D (j' + 1) (2 * k') true x =
            (haarScaleFactor j' * haarScaleFactor (j' + 1)) * (haarFather1D (dyadicPower j' * x - k') *
              haarMother1D (2 * (dyadicPower j' * x - k'))) by unfold haar1D; simp [haarAtom1D]; rw [hl]; ring),
          integral_const_mul, haff _ integrable_haarFather1D_mul_left_child_mother integral_haarFather1D_mul_left_child_mother, mul_zero]
      · rw [integral_congr_ae (ae_of_all _ fun x => show haar1D j' k' true x * haar1D (j' + 1) (2 * k') true x =
            (haarScaleFactor j' * haarScaleFactor (j' + 1)) * (haarMother1D (dyadicPower j' * x - k') *
              haarMother1D (2 * (dyadicPower j' * x - k'))) by unfold haar1D; simp [haarAtom1D]; rw [hl]; ring),
          integral_const_mul, haff _ integrable_haarMother1D_mul_left_child integral_haarMother1D_mul_left_child, mul_zero]
    · by_cases hl1 : l' = 2 * k' + 1
      · subst hl1
        cases s
        · rw [integral_congr_ae (ae_of_all _ fun x => show haar1D j' k' false x * haar1D (j' + 1) (2 * k' + 1) true x =
              (haarScaleFactor j' * haarScaleFactor (j' + 1)) * (haarFather1D (dyadicPower j' * x - k') *
                haarMother1D (2 * (dyadicPower j' * x - k') - 1)) by unfold haar1D; simp [haarAtom1D]; rw [hr]; ring),
            integral_const_mul, haff _ integrable_haarFather1D_mul_right_child_mother integral_haarFather1D_mul_right_child_mother, mul_zero]
        · rw [integral_congr_ae (ae_of_all _ fun x => show haar1D j' k' true x * haar1D (j' + 1) (2 * k' + 1) true x =
              (haarScaleFactor j' * haarScaleFactor (j' + 1)) * (haarMother1D (dyadicPower j' * x - k') *
                haarMother1D (2 * (dyadicPower j' * x - k') - 1)) by unfold haar1D; simp [haarAtom1D]; rw [hr]; ring),
            integral_const_mul, haff _ integrable_haarMother1D_mul_right_child integral_haarMother1D_mul_right_child, mul_zero]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
        by_cases hp : dyadicPower j' * x - (k' : ℝ) ∈ Set.Ico (0 : ℝ) 1
        · by_cases hc : dyadicPower (j' + 1) * x - (l' : ℝ) ∈ Set.Ico (0 : ℝ) 1
          · have hlt : ((l' - 2 * k' : ℤ) : ℝ) < 2 := by
              push_cast; linarith [hc.1, hp.2, show dyadicPower (j' + 1) * x = 2 * (dyadicPower j' * x) by rw [dyadicPower_add_one]; ring]
            have hgt : (-1 : ℝ) < ((l' - 2 * k' : ℤ) : ℝ) := by
              push_cast; linarith [hc.2, hp.1, show dyadicPower (j' + 1) * x = 2 * (dyadicPower j' * x) by rw [dyadicPower_add_one]; ring]
            have h1 : l' - 2 * k' < 2 := by exact_mod_cast hlt
            have h2 : -1 < l' - 2 * k' := by exact_mod_cast hgt
            omega
          · dsimp only [haar1D, Pi.zero_apply]; rw [haarAtom1D_eq_zero_of_notMem_Ico true hc, mul_zero, mul_zero]
        · dsimp only [haar1D, Pi.zero_apply]; rw [haarAtom1D_eq_zero_of_notMem_Ico s hp, mul_zero, zero_mul]
  induction n generalizing j k signature with
  | zero => simpa using hadj j k l signature
  | succ n ih =>
    have hshift : j + ((n + 1 + 1 : ℕ) : ℤ) = (j + 1) + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hshift]
    set g := haar1D ((j + 1) + ((n + 1 : ℕ) : ℤ)) l true
    rw [integral_congr_ae (ae_of_all _ fun x => show haar1D j k signature x * g x =
        (Real.sqrt 2)⁻¹ * (haar1D (j + 1) (2 * k) false x * g x +
          (if signature then (-1 : ℝ) else 1) * (haar1D (j + 1) (2 * k + 1) false x * g x)) by
        rw [haar1D_refine_eq]; ring),
      integral_const_mul,
      integral_add (hprod _ _ _ _ _ _) ((hprod _ _ _ _ _ _).const_mul _),
      integral_const_mul, ih (j + 1) (2 * k) false, ih (j + 1) (2 * k + 1) false]
    simp

end GaussianFields
