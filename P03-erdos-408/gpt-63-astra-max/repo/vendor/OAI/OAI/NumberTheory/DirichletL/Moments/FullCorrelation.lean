module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCorrelation

section
open scoped Classical
variable {R X Y : Type*} [CommRing R] [Fintype R] [Fintype X] [Fintype Y]

def fourierSum (ψ : AddChar R ℂ) (place : X → R) (f : X → ℂ) (h : R) : ℂ :=
  ∑ x, f x * ψ (h * place x)

section
variable (left : X → R) (right : Y → R) (f : X → ℂ) (g : Y → ℂ) (j : R)

def fullCorrelation : ℂ :=
  ∑ x, ∑ y, if left x - right y = j then f x * star (g y) else 0

omit [Fintype R] in
theorem fullCorrelation_swap :
    fullCorrelation left right f g j = star (fullCorrelation right left g f <| -j) := by
  classical
  simp only [fullCorrelation, star_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  have heq : left x - right y = j ↔ right y - left x = -j := by
    constructor <;> intro h <;> linear_combination -h
  by_cases h : left x - right y = j
  · simp [h, heq.mp h, star_mul]
  · simp [h, not_congr heq |>.mp h]

end

theorem fullCorrelation_fourier (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (left : X → R) (right : Y → R) (f : X → ℂ) (g : Y → ℂ) (j : R) :
    (∑ h : R, fourierSum ψ left f h * star (fourierSum ψ right g h) * ψ (-(h * j))) =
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
      f x * ψ (h * left x) * (star (ψ <| h * right y) * star (g y)) * ψ (-(h * j)) =
        f x * star (g y) * ψ (h * (left x - right y - j)) := by
    rw [show star (ψ <| h * right y) = ψ (-(h * right y)) by
      simpa only [← starRingEnd_apply] using AddChar.map_neg_eq_conj ψ (h * right y) |>.symm]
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
  · simp [hxy, mul_comm]
  · simp [sub_ne_zero.mpr hxy, hxy]

section FiniteField
variable {F : Type*} [Field F] [Fintype F]

section
variable (χ : MulChar F ℂ)

def shiftCorrelation (k : F) : ℂ :=
  ∑ x : F, χ x * star (χ <| x - k)

lemma character_mul_star {a : F} (ha : a ≠ 0) :
    χ a * star (χ a) = 1 := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  exact mul_inv_cancel₀ <| χ.apply_ne_zero_iff.mpr <| isUnit_iff_ne_zero.mpr ha

theorem shiftCorrelation_scale {k : F} (hk : k ≠ 0) :
    shiftCorrelation χ k = shiftCorrelation χ 1 := by
  unfold shiftCorrelation
  rw [← Equiv.mulLeft₀ k hk |>.sum_comp]
  swap
  · simp
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.mulLeft₀_apply]
  rw [show k * x - k = k * (x - 1) by ring, map_mul, map_mul, star_mul]
  trans χ k * star (χ k) * (χ x * star (χ <| x - 1))
  · ring
  · rw [character_mul_star χ hk, one_mul]

theorem shiftCorrelation_one :
    shiftCorrelation χ 1 = χ⁻¹ (-1) * jacobiSum χ χ⁻¹ := by
  simp only [shiftCorrelation, jacobiSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [MulChar.star_apply', show x - 1 = (-1) * (1 - x) by ring, map_mul]
  ring

theorem shiftCorrelation_zero :
    shiftCorrelation χ 0 = (Fintype.card F : ℂ) - 1 := by
  classical
  simp only [shiftCorrelation, sub_zero, MulChar.star_apply', ← MulChar.mul_apply,
    mul_inv_cancel]
  rw [MulChar.sum_one_eq_card_units, Fintype.card_eq_card_units_add_one (α := F)]
  simp

theorem shiftCorrelation_nonprincipal (hχ : χ ≠ 1)
    {k : F} (hk : k ≠ 0) : shiftCorrelation χ k = -1 := by
  rw [shiftCorrelation_scale χ hk, shiftCorrelation_one, jacobiSum_nontrivial_inv hχ,
    mul_neg, ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply <| isUnit_iff_ne_zero.mpr <| neg_ne_zero.mpr one_ne_zero]

end

theorem shiftCorrelation_principal {k : F} (hk : k ≠ 0) :
    shiftCorrelation (1 : MulChar F ℂ) k = (Fintype.card F : ℂ) - 2 := by
  rw [shiftCorrelation_scale _ hk, shiftCorrelation_one, inv_one,
    MulChar.one_apply <| isUnit_iff_ne_zero.mpr <| neg_ne_zero.mpr one_ne_zero, one_mul, jacobiSum_one_one]

variable (χ : MulChar F ℂ)

def localCorrelation (n₁ n₂ k : F) : ℂ :=
  fullCorrelation (fun x : F => n₂ * x) (fun y : F => n₁ * y) χ χ k

variable {n₁ n₂ : F} (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) (k : F)
include h₁ h₂

theorem localCorrelation_eq_shift :
    localCorrelation χ n₁ n₂ k = χ (n₁ / n₂) * shiftCorrelation χ (k / n₁) := by
  classical
  have hsolve (x y : F) : n₂ * x - n₁ * y = k ↔ y = (n₂ * x - k) / n₁ := by
    rw [eq_div_iff h₁]
    constructor <;> intro h <;> linear_combination -h
  unfold localCorrelation fullCorrelation
  simp only [hsolve, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Equiv.mulLeft₀ (n₁ / n₂) (div_ne_zero h₁ h₂) |>.sum_comp]
  swap
  · simp
  simp only [Equiv.mulLeft₀_apply, shiftCorrelation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  grind

theorem localCorrelation_units :
    localCorrelation χ n₁ n₂ k = χ (n₁ / n₂) *
      (if k = 0 then (Fintype.card F : ℂ) - 1
       else if χ = 1 then (Fintype.card F : ℂ) - 2 else -1) := by
  rw [localCorrelation_eq_shift χ h₁ h₂]
  by_cases hk : k = 0
  · simp [hk, shiftCorrelation_zero]
  · by_cases hχ : χ = 1
    · simp [hk, hχ, shiftCorrelation_principal <| div_ne_zero hk h₁]
    · simp [hk, hχ, shiftCorrelation_nonprincipal χ hχ <| div_ne_zero hk h₁]

end FiniteField
variable {A B : Type*} [CommRing A] [CommRing B] [Fintype A] [Fintype B]

section
variable (π : A →+* B)

def reductionMultiplicity : ℕ :=
  (Finset.univ.filter fun x : A => π x = 0).card

variable (hπ : Function.Surjective π)
include hπ

theorem sum_reduction (f : B → ℂ) :
    (∑ x : A, f (π x)) = (reductionMultiplicity π : ℂ) * ∑ y : B, f y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ π fun x => f <| π x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x : A with π x = y, f y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter.mp hx |>.2]
    _ = _ := by
      have hc := AddMonoidHom.card_fiber_eq_of_mem_range π (hπ y) <| hπ 0
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hc]
      rfl

theorem reductionMultiplicity_mul_card :
    reductionMultiplicity π * Fintype.card B = Fintype.card A := by
  have h := sum_reduction π hπ fun _ => (1 : ℂ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

theorem reductionMultiplicity_eq_pow {P c : ℕ} (hP : 0 < P) (hc : 1 ≤ c)
    (hA : Fintype.card A = P ^ c) (hB : Fintype.card B = P) :
    reductionMultiplicity π = P ^ (c - 1) := by
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [← hB, reductionMultiplicity_mul_card π hπ, hA, hB, ← pow_succ,
    Nat.sub_add_cancel hc]

end

theorem fullCorrelation_unit_right (u : Aˣ) (v k : A) (f g : A → ℂ) :
    fullCorrelation (v * ·) ((u : A) * ·) f g k =
      ∑ x : A, f x * star (g <| (↑u⁻¹ : A) * (v * x - k)) := by
  classical
  have hsolve (x y : A) : v * x - (u : A) * y = k ↔
      y = (↑u⁻¹ : A) * (v * x - k) := by
    constructor
    · intro h
      have heq : v * x - k = (u : A) * y := by linear_combination h
      simp [*]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
      ring
  simp only [fullCorrelation, hsolve, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (π : A →+* B) (hπ : Function.Surjective π)
include hπ

theorem fullCorrelation_reduction_unit_right (u : Aˣ) (v k : A) (f g : B → ℂ) :
    fullCorrelation (v * ·) ((u : A) * ·)
        (fun x => f <| π x) (fun y => g <| π y) k =
      (reductionMultiplicity π : ℂ) *
        fullCorrelation (π v * ·) (π u * ·) f g (π k) := by
  rw [fullCorrelation_unit_right]
  have hright := fullCorrelation_unit_right (Units.map π.toMonoidHom u) (π v) (π k) f g
  change fullCorrelation _ (π u * ·) _ _ _ = _ at hright
  rw [hright]
  change (∑ x : A, f (π x) * star (g <| π <| (↑u⁻¹ : A) * (v * x - k))) =
    (reductionMultiplicity π : ℂ) *
      ∑ x : B, f x * star (g <| π (↑u⁻¹ : A) * (π v * x - π k))
  simpa only [map_mul, map_sub] using
    sum_reduction π hπ fun x => f x * star (g <| π (↑u⁻¹ : A) * (π v * x - π k))

theorem fullCorrelation_reduction_unit_left (u : A) (v : Aˣ) (k : A) (f g : B → ℂ) :
    fullCorrelation ((v : A) * ·) (u * ·)
        (fun x => f <| π x) (fun y => g <| π y) k =
      (reductionMultiplicity π : ℂ) *
        fullCorrelation (π v * ·) (π u * ·) f g (π k) := by
  rw [fullCorrelation_swap, fullCorrelation_reduction_unit_right π hπ v u (-k) g f,
    fullCorrelation_swap (π v * ·) (π u * ·) f g <| π k]
  simp only [map_neg, star_mul, star_natCast]
  ring

end

section
open scoped Classical
variable {A B : Type*} [CommRing A] [CommRing B] [Fintype A] [Fintype B]

theorem fullCorrelation_ringEquiv (e : A ≃+* B) (u v k : A) (f g : B → ℂ) :
    fullCorrelation (v * ·) (u * ·)
        (fun x => f <| e x) (fun y => g <| e y) k =
      fullCorrelation (e v * ·) (e u * ·) f g (e k) := by
  unfold fullCorrelation
  apply Fintype.sum_equiv e.toEquiv
  intro x
  apply Fintype.sum_equiv e.toEquiv
  intro y
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, show v * x - u * y = k ↔ e v * e x - e u * e y = e k by
    rw [← map_mul, ← map_mul, ← map_sub, e.injective.eq_iff]]

theorem fullCorrelation_pi {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing <| R i] [∀ i, Fintype <| R i]
    (u v k : ∀ i, R i) (f g : ∀ i, R i → ℂ) :
    fullCorrelation (v * ·) (u * ·)
        (fun x => ∏ i, f i (x i)) (fun y => ∏ i, g i (y i)) k =
      ∏ i, fullCorrelation (v i * ·) (u i * ·) (f i) (g i) (k i) := by
  classical
  have hterm (x y : ∀ i, R i) :
      (if v * x - u * y = k then (∏ i, f i (x i)) * star (∏ i, g i (y i)) else 0) =
      ∏ i, if v i * x i - u i * y i = k i then f i (x i) * star (g i <| y i) else 0 := by
    by_cases h : ∀ i, v i * x i - u i * y i = k i
    · have heq : v * x - u * y = k := funext h
      simp only [heq, ite_true, h, star_prod, Finset.prod_mul_distrib]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right fun heq => hi <| congrFun heq i]
      symm
      apply Finset.prod_eq_zero <| Finset.mem_univ i
      simp only [hi, ite_false]
  simp only [fullCorrelation]
  simp_rw [hterm]
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro x _
      exact Fintype.prod_sum (fun i (y : R i) =>
        if v i * x i - u i * y = k i then f i (x i) * star (g i y) else (0 : ℂ)) |>.symm)
    (Fintype.prod_sum fun i (x : R i) => ∑ y : R i,
      if v i * x - u i * y = k i then f i x * star (g i y) else (0 : ℂ)).symm

variable {S ι : Type*} [CommRing S] [Fintype ι] {R : ι → Type*} [∀ i, CommRing <| R i]
  (e : S ≃+* (∀ i, R i)) (χ : ∀ i, MulChar (R i) ℂ)

def crtCharacter :
    MulChar S ℂ where
  toFun x := ∏ i, χ i (e x i)
  map_one' := by simp
  map_mul' := by intro x y; simp [map_mul, Finset.prod_mul_distrib]
  map_nonunit' := by
    intro x hx
    have hn : ¬IsUnit (e x) := fun h => hx <| isUnit_map_iff e x |>.mp h
    have hsome : ∃ i, ¬IsUnit (e x i) := by
      by_contra h
      apply hn
      exact Pi.isUnit_iff.mpr <| by simpa only [not_exists, not_not] using h
    obtain ⟨i, hi⟩ := hsome
    exact Finset.prod_eq_zero (Finset.mem_univ i) <| χ i |>.map_nonunit hi

@[simp] theorem crtCharacter_apply (x : S) :
    crtCharacter e χ x = ∏ i, χ i (e x i) := rfl

end

section
open scoped Classical
variable {A : Type*} [CommRing A]

section
variable (d a m : A) (hm : m = d * a)

def scaledResidue :
    A ⧸ Ideal.span {d} → A ⧸ Ideal.span {m} := fun x =>
  Quotient.liftOn' x (fun z => Ideal.Quotient.mk (Ideal.span {m}) <| a * z) <| by
    intro x y hxy
    apply Ideal.Quotient.eq.mpr
    have hd : d ∣ x - y := Ideal.mem_span_singleton.mp
      <| Ideal.span {d} |>.quotientRel_def.mp hxy
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨z, hz⟩ := hd
    refine ⟨z, ?_⟩
    rw [hm, ← mul_sub, hz]
    ring

@[simp] theorem scaledResidue_mk (x : A) :
    scaledResidue d a m hm (Ideal.Quotient.mk (Ideal.span {d}) x) =
      Ideal.Quotient.mk (Ideal.span {m}) (a * x) := rfl

end

def fullModulusCorrelation (u v : A)
    [Fintype <| A ⧸ Ideal.span {u}] [Fintype <| A ⧸ Ideal.span {v}]
    (χu : MulChar (A ⧸ Ideal.span {u}) ℂ)
    (χv : MulChar (A ⧸ Ideal.span {v}) ℂ) (j : A) : ℂ :=
  fullCorrelation (scaledResidue u v (u * v) rfl)
    (scaledResidue v u (u * v) <| mul_comm u v) χu χv
    <| Ideal.Quotient.mk (Ideal.span {u * v}) j

theorem scaledResidue_congruence (u v x y j : A) :
    scaledResidue u v (u * v) rfl (Ideal.Quotient.mk (Ideal.span {u}) x) -
      scaledResidue v u (u * v) (mul_comm u v)
        (Ideal.Quotient.mk (Ideal.span {v}) y) =
      Ideal.Quotient.mk (Ideal.span {u * v}) j ↔
      u * v ∣ v * x - u * y - j := by
  rw [scaledResidue_mk, scaledResidue_mk, ← map_sub, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton

theorem fullModulusCorrelation_fourier (u v : A)
    [Fintype <| A ⧸ Ideal.span {u}] [Fintype <| A ⧸ Ideal.span {v}]
    [Fintype <| A ⧸ Ideal.span {u * v}]
    (χu : MulChar (A ⧸ Ideal.span {u}) ℂ)
    (χv : MulChar (A ⧸ Ideal.span {v}) ℂ) (j : A)
    (ψ : AddChar (A ⧸ Ideal.span {u * v}) ℂ) (hψ : ψ.IsPrimitive) :
    (∑ h : A ⧸ Ideal.span {u * v},
      fourierSum ψ (scaledResidue u v (u * v) rfl) χu h *
        star (fourierSum ψ (scaledResidue v u (u * v) <| mul_comm u v) χv h) *
          ψ (-(h * Ideal.Quotient.mk (Ideal.span {u * v}) j))) =
      (Fintype.card <| A ⧸ Ideal.span {u * v} : ℂ) * fullModulusCorrelation u v χu χv j :=
  fullCorrelation_fourier ψ hψ _ _ χu χv _

theorem common_divisor_frequency {u v d x y j : A}
    (hdu : d ∣ u) (hdv : d ∣ v) (hcong : u * v ∣ v * x - u * y - j) : d ∣ j := by
  have hleft := dvd_sub (hdv.trans <| dvd_mul_right v x)
    <| hdu.trans <| dvd_mul_right u y
  have hdiff := dvd_sub hleft <| hdu.trans (dvd_mul_right u v) |>.trans hcong
  convert hdiff using 1 ; ring

theorem fullModulusCorrelation_eq_zero_of_common_not_dvd (u v d j : A)
    [Fintype <| A ⧸ Ideal.span {u}] [Fintype <| A ⧸ Ideal.span {v}]
    (χu : MulChar (A ⧸ Ideal.span {u}) ℂ)
    (χv : MulChar (A ⧸ Ideal.span {v}) ℂ)
    (hdu : d ∣ u) (hdv : d ∣ v) (hdj : ¬d ∣ j) :
    fullModulusCorrelation u v χu χv j = 0 := by
  unfold fullModulusCorrelation fullCorrelation
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  refine Quotient.inductionOn₂' x y ?_
  intro a b
  exact ite_eq_right <| by
    intro h
    exact hdj <| common_divisor_frequency hdu hdv <| scaledResidue_congruence u v a b j |>.mp h

variable [IsDomain A]

theorem scaledResidue_injective (d a m : A) (hm : m = d * a) (ha : a ≠ 0) :
    Function.Injective <| scaledResidue d a m hm := by
  intro x y
  refine Quotient.inductionOn₂' x y ?_
  intro r s hrs
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  have hd := Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp hrs
  rw [hm, ← mul_sub, mul_comm d a] at hd
  exact mul_dvd_mul_iff_left ha |>.mp hd

end
open scoped Classical
open NumberField
variable {K : Type*} [Field K] [NumberField K]

local instance : Infinite <| 𝓞 K := Module.Free.infinite ℤ <| 𝓞 K

section
variable (P : Ideal <| 𝓞 K) {c : ℕ} (hc : 1 ≤ c)

def primePowerReduction :
    (𝓞 K ⧸ P ^ c) →+* (𝓞 K ⧸ P) :=
  Ideal.Quotient.factor <| by simpa using Ideal.pow_le_pow_right (I := P) hc

omit [NumberField K] in
theorem primePowerReduction_surjective :
    Function.Surjective <| primePowerReduction P hc :=
  Ideal.Quotient.factor_surjective _

theorem primePowerReduction_multiplicity
    [Fintype <| 𝓞 K ⧸ P ^ c] [Fintype <| 𝓞 K ⧸ P] :
    reductionMultiplicity (primePowerReduction P hc) = Ideal.absNorm P ^ (c - 1) := by
  have hcard (I : Ideal <| 𝓞 K) [Fintype <| 𝓞 K ⧸ I] :
      Fintype.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  refine reductionMultiplicity_eq_pow _ (primePowerReduction_surjective P hc)
      (P := Ideal.absNorm P) ?_ hc ?_ ?_
  · rw [← hcard P]
    exact Fintype.card_pos
  · rw [hcard, map_pow]
  · exact hcard P

variable (χ : MulChar (𝓞 K ⧸ P) ℂ)

def primePowerCharacter : MulChar (𝓞 K ⧸ P ^ c) ℂ where
  __ := χ.toMonoidHom.comp (primePowerReduction P hc).toMonoidHom
  map_nonunit' := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change χ (Ideal.Quotient.mk P a) = 0
    apply χ.map_nonunit
    intro ha
    exact hx <| Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P (by omega) |>.mpr ha

omit [NumberField K] in
@[simp] theorem primePowerCharacter_apply (x : 𝓞 K ⧸ P ^ c) :
    primePowerCharacter P hc χ x = χ (primePowerReduction P hc x) := rfl

end

section Local
variable (P : Ideal <| 𝓞 K) [P.IsMaximal] {c : ℕ} (hc : 1 ≤ c)
variable [Fintype <| 𝓞 K ⧸ P ^ c] [Fintype <| 𝓞 K ⧸ P]

local instance : Field <| 𝓞 K ⧸ P := Ideal.Quotient.field P

theorem primePower_localCorrelation (χ : MulChar (𝓞 K ⧸ P) ℂ)
    (u : (𝓞 K ⧸ P ^ c)ˣ) (v k : 𝓞 K ⧸ P ^ c) :
    fullCorrelation (v * ·) ((u : 𝓞 K ⧸ P ^ c) * ·)
      (fun x => (χ ^ c) <| primePowerReduction P hc x)
      (fun y => (χ ^ c) <| primePowerReduction P hc y) k =
    (Ideal.absNorm P : ℂ) ^ (c - 1) *
      localCorrelation (χ ^ c) (primePowerReduction P hc u)
        (primePowerReduction P hc v) (primePowerReduction P hc k) := by
  rw [fullCorrelation_reduction_unit_right _ <| primePowerReduction_surjective P hc,
    primePowerReduction_multiplicity, Nat.cast_pow]
  rfl

end Local

end OAI.SevenEighths.CenteredMomentCorrelation
