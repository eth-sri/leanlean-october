module

public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalBound

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorWitnessArithmetic
open scoped Classical
open HeckeFamily UniqueFactorizationMonoid CompletedGauss

def cutoffCoefficient (V : ℝ → ℂ) (D : ℝ) (I : HeckeIdeal) : ℂ :=
  if I = 0 then 0 else
    ∑' p : MulFiber I, (moebius p.val.1 : ℂ) * V (𝒩 p.val.1 / D)

theorem fiber_norm_le {I : HeckeIdeal} (hI : I ≠ 0) (p : MulFiber I) :
    Ideal.absNorm p.val.1 ≤ Ideal.absNorm I := by
  apply Nat.le_of_dvd
    <| Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  exact map_dvd Ideal.absNorm ⟨p.val.2, p.property.symm⟩

section
variable (V : ℝ → ℂ) (D : ℝ)

theorem cutoffCoefficient_small (hD : 0 < D)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (I : HeckeIdeal) (hI : 𝒩 I ≤ D) :
    cutoffCoefficient V D I = if I = 1 then 1 else 0 := by
  by_cases hI0 : I = 0
  · simp [cutoffCoefficient, hI0]
  · rw [cutoffCoefficient, ite_eq_right hI0]
    have heq : (fun p : MulFiber I => (moebius p.val.1 : ℂ) * V (𝒩 p.val.1 / D)) =
        (fun p : MulFiber I => (moebius p.val.1 : ℂ)) := by
      funext p
      rw [hV _ (div_nonneg (by positivity) hD.le) <| div_le_one hD |>.mpr ?_, mul_one]
      exact (by exact_mod_cast fiber_norm_le hI0 p : 𝒩 p.val.1 ≤ Ideal.absNorm I).trans hI
    rw [heq]
    exact mulFiber_moebius_sum I hI0

theorem cutoffCoefficient_tail (hD : 2 ≤ D)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (I : HeckeIdeal) :
    cutoffCoefficient V D I * (1 - V (2 * 𝒩 I / D)) =
      cutoffCoefficient V D I - if I = 1 then 1 else 0 := by
  have hD0 : 0 < D := by linarith
  by_cases hI : 𝒩 I ≤ D
  · rw [cutoffCoefficient_small V D hD0 hV I hI]
    by_cases hI1 : I = 1
    · subst I
      simp only [map_one, Nat.cast_one, mul_one, ite_true, one_mul, sub_self]
      rw [hV _ (by positivity) <| div_le_one hD0 |>.mpr hD, sub_self]
    · simp only [hI1, ite_false, zero_mul, sub_zero]
  · have hv : V (2 * 𝒩 I / D) = 0 := by
      apply hVzero
      apply le_div_iff₀ hD0 |>.mpr
      linarith [lt_of_not_ge hI]
    have hI1 : I ≠ 1 := by
      intro hh
      subst I
      simp only [map_one, Nat.cast_one] at hI
      linarith
    rw [hv, sub_zero, mul_one, ite_eq_right hI1, sub_zero]

end

variable (χ : Character) (V : ℝ → ℂ) (D : ℝ)

section
variable (s : ℂ) (Y : ℝ) (I : HeckeIdeal)

theorem weighted_fiber :
    (∑' p : MulFiber I, (moebius p.val.1 : ℂ) * V (𝒩 p.val.1 / D) *
      IdealEuler.weighted (idealCoeff χ) s (p.val.1 * p.val.2)) =
      cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I := by
  by_cases hI : I = 0
  · subst I
    have hz (p : MulFiber 0) : IdealEuler.weighted (idealCoeff χ) s (p.val.1 * p.val.2) = 0 := by
      rw [p.property, map_zero]
    simp [hz, cutoffCoefficient]
  · rw [cutoffCoefficient, ite_eq_right hI, ← tsum_mul_right]
    apply tsum_congr
    intro p
    rw [p.property]

def exponentialTerm : ℂ :=
  cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I *
    Complex.exp (-(𝒩 I : ℂ) / (Y : ℂ))

end

variable (hD : 2 ≤ D) (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1) (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0)
  (s : ℂ) (Y : ℝ)
include hD hV hVzero

theorem exponentialTerm_tail (I : HeckeIdeal) :
    exponentialTerm χ V D s Y I * (1 - V (2 * 𝒩 I / D)) =
      exponentialTerm χ V D s Y I - if I = 1 then Complex.exp <| -1 / (Y : ℂ) else 0 := by
  have h := cutoffCoefficient_tail V D hD hV hVzero I
  unfold exponentialTerm
  calc
    _ = cutoffCoefficient V D I * (1 - V (2 * 𝒩 I / D)) *
        IdealEuler.weighted (idealCoeff χ) s I * Complex.exp (-(𝒩 I : ℂ) / (Y : ℂ)) := by ring
    _ = _ := by
      rw [h]
      by_cases hI : I = 1
      · subst I
        simp only [ite_true, map_one, Nat.cast_one, Complex.ofReal_one, mul_one]
        ring
      · simp only [hI, ite_false, sub_zero]

theorem exponential_sum_tail (hsum : Summable <| exponentialTerm χ V D s Y) :
    (∑' I : HeckeIdeal, exponentialTerm χ V D s Y I * (1 - V (2 * 𝒩 I / D))) =
      (∑' I : HeckeIdeal, exponentialTerm χ V D s Y I) - Complex.exp (-1 / (Y : ℂ)) := by
  simp_rw [exponentialTerm_tail χ V D hD hV hVzero s Y]
  rw [hsum.tsum_sub ((hasSum_ite_eq (1 : HeckeIdeal) (Complex.exp <| -1 / (Y : ℂ))).summable)]
  simp

end OAI.SevenEighths.HeckeDetectorWitnessArithmetic

namespace OAI.SevenEighths.HeckeDetectorPartition
open scoped Classical
open DyadicTransfer

theorem partition (V : ℝ → ℂ)
    (hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → V y = 1)
    (hlarge : ∀ y : ℝ, 2 ≤ y → V y = 0)
    (n J : ℕ) (hn : 1 ≤ n) (hJ : (n : ℝ) ≤ (2 : ℝ)^J) :
    (∑ j ∈ Finset.range <| J+1, annularCutoff V ((n : ℝ)/(2 : ℝ)^j)) = 1 := by
  rw [partial_partition,
    hsmall _ (by positivity) <| div_le_one (by positivity) |>.mpr hJ]
  simp [*]

section
variable {A : Type*} (S : Finset A) (a : A → ℂ) (n m : A → ℕ) (V : ℝ → ℂ)
  (hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → V y = 1) (hlarge : ∀ y : ℝ, 2 ≤ y → V y = 0)
include hsmall hlarge

theorem finite_pair_reassembly (J K : ℕ)
    (hn : ∀ p ∈ S, 1 ≤ n p ∧ (n p : ℝ) ≤ (2 : ℝ)^J)
    (hm : ∀ p ∈ S, 1 ≤ m p ∧ (m p : ℝ) ≤ (2 : ℝ)^K) :
    (∑ p ∈ S, a p) =
      ∑ j ∈ Finset.range <| J+1, ∑ k ∈ Finset.range <| K+1, ∑ p ∈ S,
        a p * annularCutoff V ((n p : ℝ)/(2 : ℝ)^j) *
          annularCutoff V ((m p : ℝ)/(2 : ℝ)^k) := by
  symm
  calc
    _ = ∑ p ∈ S, ∑ j ∈ Finset.range <| J+1, ∑ k ∈ Finset.range <| K+1,
        a p * annularCutoff V ((n p : ℝ)/(2 : ℝ)^j) *
          annularCutoff V ((m p : ℝ)/(2 : ℝ)^k) := Eq.trans (by
          apply Finset.sum_congr rfl
          intro j hj
          exact Finset.sum_comm)
        Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp_rw [← Finset.mul_sum]
      rw [partition V hsmall hlarge (m p) K (hm p hp).1 (hm p hp).2]
      simp only [mul_one]
      rw [← Finset.mul_sum, partition V hsmall hlarge (n p) J (hn p hp).1 (hn p hp).2,
        mul_one]

theorem annular_support (x : ℝ) (hx : 0 ≤ x) (j : ℕ)
    (hne : annularCutoff V (x/(2 : ℝ)^j) ≠ 0) :
    (2 : ℝ)^j / 2 < x ∧ x < 2*(2 : ℝ)^j := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  have hlo : 1/2 < x/(2 : ℝ)^j := by
    by_contra h
    have hh := le_of_not_gt h
    apply hne
    rw [annularCutoff, hsmall _ (div_nonneg hx hp.le) <| by linarith, hsmall _ (by positivity) <| by linarith]
    ring
  have hhi : x/(2 : ℝ)^j < 2 := by
    by_contra h
    apply hne
    exact annularCutoff_eq_zero_of_two_le V hlarge <| le_of_not_gt h
  constructor
  · have := lt_div_iff₀ hp |>.mp hlo
    linarith
  · exact div_lt_iff₀ hp |>.mp hhi

end

section
variable (X : ℝ)

def length : ℕ := ⌈Real.logb 2 X⌉₊

theorem norm_le_last_scale (hX : 0 < X) : X ≤ (2 : ℝ)^length X := by
  simpa only [Real.rpow_natCast, length] using (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hX |>.mp
    <| Nat.le_ceil <| Real.logb 2 X)

theorem length_bound (hX : 1 ≤ X) :
    (length X : ℝ) + 1 < Real.logb 2 X + 2 := by
  have hlog : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  have h := Nat.ceil_lt_add_one hlog
  change (⌈Real.logb 2 X⌉₊ : ℝ) + 1 < _
  linarith

end

theorem pair_scale_bounds (V T : ℝ → ℂ)
    (hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → V y = 1)
    (hlarge : ∀ y : ℝ, 2 ≤ y → V y = 0)
    (hterm : ∀ y : ℝ, 2 ≤ y → T y = 0)
    (x y D U : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 < D) (hU : 0 < U)
    (j k : ℕ)
    (hj : annularCutoff V (x/(2 : ℝ)^j) ≠ 0)
    (hk : annularCutoff V (y/(2 : ℝ)^k) ≠ 0)
    (hfirst : V (x/D) ≠ 0)
    (hproduct : 1 - V (2*(x*y)/D) ≠ 0)
    (hterminal : T (x*y/U) ≠ 0) :
    (2 : ℝ)^j < 4*D ∧ D/8 < (2 : ℝ)^j*(2 : ℝ)^k ∧
      (2 : ℝ)^j*(2 : ℝ)^k < 8*U := by
  obtain ⟨hjlo,hjhi⟩ := annular_support V hsmall hlarge x hx j hj
  obtain ⟨hklo,hkhi⟩ := annular_support V hsmall hlarge y hy k hk
  have hxd : x < 2*D := by
    by_contra h
    apply hfirst
    apply hlarge
    exact le_div_iff₀ hD |>.mpr <| le_of_not_gt h
  have hprod : D < 2*(x*y) := by
    by_contra h
    apply hproduct
    rw [hsmall _ (by positivity) <| div_le_one hD |>.mpr <| le_of_not_gt h]
    ring
  have hxyU : x*y < 2*U := by
    by_contra h
    apply hterminal
    apply hterm
    exact le_div_iff₀ hU |>.mpr <| le_of_not_gt h
  have hlo : (2 : ℝ)^j*(2 : ℝ)^k/4 < x*y := by
    have h1 := mul_lt_mul_of_pos_right hjlo <| show 0 < y by linarith
    have h2 := mul_lt_mul_of_pos_left hklo <| show 0 < (2 : ℝ)^j/2 by positivity
    nlinarith
  have hhi : x*y < 4*((2 : ℝ)^j*(2 : ℝ)^k) := by
    have h1 := mul_lt_mul_of_pos_right hjhi <| show 0 < y by linarith
    have h2 := mul_lt_mul_of_pos_left hkhi <| show 0 < 2*(2 : ℝ)^j by positivity
    nlinarith
  constructor
  · linarith
  constructor <;> linarith

section
variable (χ : HeckeFamily.Character) (V T : ℝ → ℂ)

def pairCoefficient
    (D Y U : ℝ) (s : ℂ) (p : HeckeIdeal × HeckeIdeal) : ℂ :=
  (UniqueFactorizationMonoid.moebius p.1 : ℂ) * V (𝒩 p.1/D) *
    IdealEuler.weighted (HeckeFamily.idealCoeff χ) s (p.1*p.2) *
    Complex.exp (-(𝒩 (p.1*p.2) : ℂ)/(Y : ℂ)) *
    (1-V (2*𝒩 (p.1*p.2)/D)) * T (𝒩 (p.1*p.2)/U)

theorem actual_pair_reassembly (hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → V y = 1)
    (hlarge : ∀ y : ℝ, 2 ≤ y → V y = 0)
    (D Y U X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) (s : ℂ)
    (S : Finset (HeckeIdeal × HeckeIdeal))
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      𝒩 p.1 ≤ X ∧ 𝒩 p.2 ≤ Z) :
    (∑ p ∈ S, pairCoefficient χ V T D Y U s p) =
      ∑ j ∈ Finset.range <| length X+1, ∑ k ∈ Finset.range <| length Z+1, ∑ p ∈ S,
        pairCoefficient χ V T D Y U s p *
          annularCutoff V (𝒩 p.1/(2 : ℝ)^j) *
          annularCutoff V (𝒩 p.2/(2 : ℝ)^k) := by
  apply finite_pair_reassembly S _ _ _ V hsmall hlarge
  · intro p hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (hS p hp).1,
      hS p hp |>.2.2.1.trans <| norm_le_last_scale X hX⟩
  · intro p hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (hS p hp).2.1,
      hS p hp |>.2.2.2.trans <| norm_le_last_scale Z hZ⟩

end

theorem exists_large_pair (J K : ℕ) (F : ℕ → ℕ → ℂ) :
    ∃ j ∈ Finset.range <| J+1, ∃ k ∈ Finset.range <| K+1,
      ‖∑ j ∈ Finset.range <| J+1, ∑ k ∈ Finset.range <| K+1, F j k‖ ≤
        ((J+1 : ℕ) : ℝ)*((K+1 : ℕ) : ℝ)*‖F j k‖ := by
  let S := (Finset.range <| J+1) ×ˢ (Finset.range <| K+1)
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun p => ‖F p.1 p.2‖) ⟨(0,0), by simp [S]⟩
  obtain ⟨hj,hk⟩ := Finset.mem_product.mp hp
  refine ⟨p.1,hj,p.2,hk,?_⟩
  exact le_trans
    (le_of_eq_of_le (by rw [Finset.sum_product]) <| norm_sum_le _ _)
    <| le_of_le_of_eq (Finset.sum_le_sum hmax) <| by simp [S, Finset.card_product, mul_assoc]

end OAI.SevenEighths.HeckeDetectorPartition
