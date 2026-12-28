module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentCorrelation

noncomputable section

variable {R X Y : Type*} [CommRing R] [Fintype R] [Fintype X] [Fintype Y]

def fourierSum (ψ : AddChar R ℂ) (place : X → R) (f : X → ℂ) (h : R)  :=
  ∑ x, f x * ψ (h * place x)

section
variable (left : X → R) (right : Y → R) (f : X → ℂ) (g : Y → ℂ) (j : R)

def fullCorrelation  :=
  ∑ x, ∑ y, if left x - right y = j then f x * star (g y) else 0

omit [Fintype R] in
theorem fullCorrelation_swap :
    fullCorrelation left right f g j = star (fullCorrelation right left g f (-j)) := by
  classical
  simp only [fullCorrelation, star_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : left x - right y = j
  · simp [h, (show left x - right y = j ↔ right y - left x = -j by grind).mp h, star_mul]
  grind

end

theorem fullCorrelation_fourier (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (left : X → R) (right : Y → R) (f) (g) (j) :
    ∑ h : R, fourierSum ψ left f h * star (fourierSum ψ right g h) * ψ (-(h * j)) =
      (Fintype.card R : ℂ) * fullCorrelation left right f g j := by
  classical
  simp only [fourierSum, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hphase (h : R) (x : X) (y : Y) :
      f x * ψ (h * left x) * (star (ψ (h * right y)) * star (g y)) * ψ (-(h * j)) =
        f x * star (g y) * ψ (h * (left x - right y - j)) := by
    rw [show star (ψ (h * right y)) = ψ _ by simpa  using (AddChar.map_neg_eq_conj ψ (h * right y)).symm]
    calc
      _ = f x * star (g y) *
          (ψ (h * left x) * ψ (-(h * right y)) * ψ (-(h * j))) := by ring
      _ = _ := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 2
        ring
  simp_rw [hphase, ← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
  simp only [fullCorrelation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : left x - right y = j
  · grind
  · simp [sub_ne_zero.mpr hxy, hxy]

section

variable {F : Type*} [Field F] [Fintype F]

section
variable (χ : MulChar F ℂ)

def shiftCorrelation (k)  :=
  ∑ x : F, χ x * star (χ (x - k))

lemma character_mul_star {a } (ha : a ≠ 0) :
    χ a * star (χ a) = 1 := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  exact mul_inv_cancel₀ (χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ha))

theorem shiftCorrelation_scale {k } (hk : k ≠ 0) :
    shiftCorrelation χ k = shiftCorrelation χ 1 := by
  unfold shiftCorrelation
  rw [← (Equiv.mulLeft₀ k hk).sum_comp]
  swap
  · simp
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.mulLeft₀_apply]
  rw [show k * x - k = k * (x - 1) by ring, map_mul, map_mul, star_mul]
  grind [character_mul_star]

theorem shiftCorrelation_one :
    shiftCorrelation χ 1 = χ⁻¹ (-1) * jacobiSum χ χ⁻¹ := by
  simp only [shiftCorrelation, jacobiSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [MulChar.star_apply', show x - 1 = -1 * (1 - x) by ring, map_mul]
  ring

theorem shiftCorrelation_zero :
    shiftCorrelation χ 0 = Fintype.card F - 1 := by
  classical
  simp only [shiftCorrelation, sub_zero, MulChar.star_apply', ← MulChar.mul_apply,
    mul_inv_cancel]
  rw [MulChar.sum_one_eq_card_units, Fintype.card_eq_card_units_add_one (α := F)]
  simp

def localCorrelation (n₁ n₂ k)  :=
  fullCorrelation (fun x => n₂ * x) (fun y => n₁ * y) χ χ k

theorem localCorrelation_eq_shift {n₁ n₂ }
    (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) (k) :
    localCorrelation χ n₁ n₂ k = χ (n₁ / n₂) * shiftCorrelation χ (k / n₁) := by
  classical
  have hsolve (x y : F) : n₂ * x - n₁ * y = k ↔ y = (n₂ * x - k) / n₁ := by
    grind
  unfold localCorrelation fullCorrelation
  simp only [hsolve, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← (Equiv.mulLeft₀ (n₁ / n₂) (div_ne_zero h₁ h₂)).sum_comp]
  swap
  · simp
  simp only [Equiv.mulLeft₀_apply, shiftCorrelation, Finset.mul_sum]
  grind

end

theorem localCorrelation_units (χ : MulChar F ℂ) {n₁ n₂ }
    (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) (k) :
    localCorrelation χ n₁ n₂ k = χ (n₁ / n₂) *
      if k = 0 then (Fintype.card F : ℂ) - 1
       else if χ = 1 then (Fintype.card F : ℂ) - 2 else -1 := by
  rw [localCorrelation_eq_shift χ h₁ h₂]
  by_cases hk : k = 0
  · simp [hk, shiftCorrelation_zero]
  · by_cases hχ : χ = 1
    · simp [hk, hχ, show shiftCorrelation (1 : MulChar F ℂ) (k / n₁) = (Fintype.card F : ℂ) - 2 by
        rw [shiftCorrelation_scale _ (div_ne_zero hk h₁), shiftCorrelation_one, inv_one,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)), one_mul, jacobiSum_one_one]]
    · simp [hk, hχ, show shiftCorrelation χ (k / n₁) = -1 by
        rw [shiftCorrelation_scale χ (div_ne_zero hk h₁), shiftCorrelation_one, jacobiSum_nontrivial_inv hχ,
          mul_neg, ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))]]

end

variable {A B : Type*} [CommRing A] [CommRing B] [Fintype A] [Fintype B]

section
variable (π : A →+* B)

def reductionMultiplicity  :=
  (Finset.univ.filter fun x => π x = 0).card

section
variable (hπ : Function.Surjective π)
include hπ

theorem sum_reduction (f : B → ℂ) :
    ∑ x : A, f (π x) = (reductionMultiplicity π : ℂ) * ∑ y : B, f y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ π (fun x => f _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x : A with π x = y, f y := by
      apply Finset.sum_congr rfl
      grind
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [AddMonoidHom.card_fiber_eq_of_mem_range π (hπ y) (hπ 0)]
      rfl

theorem reductionMultiplicity_eq_pow
    {P c } (hP : 0 < P) (hc : 1 ≤ c)
    (hA : Fintype.card A = P ^ c) (hB : Fintype.card B = P) :
    reductionMultiplicity π = P ^ (c - 1) := by
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [← hB, show reductionMultiplicity π * Fintype.card B = Fintype.card A by
      have h := sum_reduction π hπ (fun _ => (1 : ℂ))
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      exact_mod_cast h.symm, hA, hB, ← pow_succ,
    Nat.sub_add_cancel hc]

end

end

theorem fullCorrelation_unit_right (u : Aˣ) (v k : A) (f g : A → ℂ) :
    fullCorrelation (fun x => v * x) (fun y => (u : A) * y) f g k =
      ∑ x : A, f x * star (g ((↑u⁻¹ : A) * (v * x - k))) := by
  classical
  have hsolve (x y : A) : v * x - u * y = k ↔
      y = ↑u⁻¹ * (v * x - k) := by
    constructor
    · intro h
      rw [show v * x - k = u * y by linear_combination h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
      ring
  simp only [fullCorrelation, hsolve, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (π : A →+* B) (hπ : Function.Surjective π)
include hπ

theorem fullCorrelation_reduction_unit_right (u : Aˣ) (v k) (f g) :
    fullCorrelation (fun x : A => v * x) (fun y : A => u * y)
        (fun x => f (π x)) (fun y => g (π y)) k =
      reductionMultiplicity π *
        fullCorrelation (fun x : B => π v * x) (fun y : B => π u * y) f g (π k) := by
  rw [fullCorrelation_unit_right]
  have hright := fullCorrelation_unit_right (Units.map π.toMonoidHom u) (π v) (π k) f g
  change fullCorrelation _ (fun y : B => π u * y) _ _ _ = _ at hright
  rw [hright]
  change ∑ x : A, f (π x) * star (g (π _)) =
    (reductionMultiplicity π : ℂ) *
      ∑ x : B, f x * star (g (π (↑u⁻¹ : A) * (π v * x - π k)))
  simpa only [map_mul, map_sub] using
    sum_reduction π hπ (fun x => f x * star (g (π _ * (π v * x - π k))))

theorem fullCorrelation_reduction_unit_left (u) (v : Aˣ) (k) (f g) :
    fullCorrelation (fun x : A => v * x) (fun y : A => u * y)
        (fun x => f (π x)) (fun y => g (π y)) k =
      reductionMultiplicity π *
        fullCorrelation (fun x : B => π v * x) (fun y : B => π u * y) f g (π k) := by
  rw [fullCorrelation_swap, fullCorrelation_reduction_unit_right π hπ v u _ g f, fullCorrelation_swap _ _ f g _]
  simp
