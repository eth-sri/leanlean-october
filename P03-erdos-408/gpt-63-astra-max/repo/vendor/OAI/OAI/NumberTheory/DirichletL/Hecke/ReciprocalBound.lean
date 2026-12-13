module

public import OAI.NumberTheory.DirichletL.Hecke.IdealBridge
public import OAI.NumberTheory.DirichletL.IdealEuler

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeFamily

private instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

variable (χ : Character)

theorem idealCoeff_norm_le_one (I : Ideal O) : ‖idealCoeff χ I‖ ≤ 1 := by
  let := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  apply IdealCharacter.norm_ofResidue_le_one

theorem idealTerm_eq_weighted (s : ℂ) (I : Ideal O) :
    idealTerm χ s I = IdealEuler.weighted (idealCoeff χ) s I := by
  change idealCoeff χ I / (Ideal.absNorm I : ℂ)^s =
    idealCoeff χ I * CubicEisenstein.fullIdealWeight s I
  by_cases hI : I = 0
  · rw [hI, map_zero]
    simp
  · simp only [CubicEisenstein.fullIdealWeight, hI, ite_false,
      Complex.cpow_neg, div_eq_mul_inv]

variable {s : ℂ} (hs : 1 < s.re)
include hs

theorem LFunction_eq_series :
    LFunction χ s = IdealEuler.series (idealCoeff χ) s := by
  rw [LFunction_eq_ideal_tsum χ hs]
  exact tsum_congr <| idealTerm_eq_weighted χ s

theorem LFunction_ne_zero_of_one_lt_re :
    LFunction χ s ≠ 0 := by
  rw [LFunction_eq_series χ hs]
  exact IdealEuler.series_ne_zero (idealCoeff χ) (idealCoeff_norm_le_one χ) s hs

theorem inverseSeries_mul_LFunction :
    IdealEuler.inverseSeries (idealCoeff χ) s * LFunction χ s = 1 := by
  rw [LFunction_eq_series χ hs]
  exact IdealEuler.inverseSeries_mul_series (idealCoeff χ) (idealCoeff_norm_le_one χ) s hs

end OAI.SevenEighths.HeckeFamily

namespace OAI.SevenEighths.HeckeZeroSupremum
open HeckeFamily

def zeroRealParts : Set ℝ :=
  {x | ∃ (χ : Character) (s : ℂ), 0 < s.re ∧
    (s ≠ 1 ∨ χ.residue ≠ 1) ∧ LFunction χ s = 0 ∧ s.re = x}

def zeroSetWithSentinel : Set ℝ := insert (1 / 2) zeroRealParts
def beta : ℝ := sSup zeroSetWithSentinel

theorem zeroRealParts_le_one {x : ℝ} (hx : x ∈ zeroRealParts) : x ≤ 1 := by
  obtain ⟨χ, s, _, _, hz, rfl⟩ := hx
  by_contra h
  exact LFunction_ne_zero_of_one_lt_re χ (lt_of_not_ge h) hz

theorem zeroSet_bddAbove : BddAbove zeroSetWithSentinel := by
  refine ⟨1, ?_⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · norm_num
  · exact zeroRealParts_le_one hx

theorem zeroSet_nonempty : zeroSetWithSentinel.Nonempty :=
  Set.insert_nonempty _ _

theorem half_le_beta : (1 / 2 : ℝ) ≤ beta :=
  le_csSup zeroSet_bddAbove <| Set.mem_insert _ _

theorem beta_le_one : beta ≤ 1 := by
  apply csSup_le zeroSet_nonempty
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · norm_num
  · exact zeroRealParts_le_one hx

variable (χ : Character) {s : ℂ}

theorem zero_re_le_beta (hs : 0 < s.re)
    (hpole : s ≠ 1 ∨ χ.residue ≠ 1) (hz : LFunction χ s = 0) :
    s.re ≤ beta :=
  le_csSup zeroSet_bddAbove <| Set.mem_insert_of_mem _ ⟨χ, s, hs, hpole, hz, rfl⟩

theorem LFunction_ne_zero_of_beta_lt
    (hs : beta < s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) :
    LFunction χ s ≠ 0 := by
  intro hz
  exact (not_lt_of_ge <| zero_re_le_beta χ (lt_trans (by linarith [half_le_beta]) hs) hpole hz) hs

end OAI.SevenEighths.HeckeZeroSupremum

namespace OAI.SevenEighths.HeckeReciprocal
open scoped Classical
open HeckeFamily HeckeCharacterAnalytic HeckeCoordinates

theorem coefficients_sum_ne_zero_of_principal (χ : Character) (hχ : χ.residue = 1) :
    (∑ a, coefficients χ a) ≠ 0 := by
  let :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let : Fintype <| O ⧸ χ.modulus := Fintype.ofFinite _
  let e := Equiv.prodCongr (finCastEquiv χ.period) <| finCastEquiv χ.period
  have heq : (∑ a, coefficients χ a) =
      (Nat.card (coordinateQuotientHom χ).ker : ℂ) *
        (Fintype.card (O ⧸ χ.modulus)ˣ : ℂ) := Eq.trans
      (by
        apply Finset.sum_congr rfl
        intro a _
        exact coefficients_eq_quotient_character χ a)
      <| Eq.trans
        (e.bijective.sum_comp fun a => χ.residue <| coordinateQuotientHom χ a)
        <| by
        rw [sum_comp_additiveHom _ <| coordinateQuotientHom_surjective χ, hχ,
          MulChar.sum_one_eq_card_units]
  rw [heq]
  apply mul_ne_zero
  · exact_mod_cast Nat.card_pos (α := coordinateQuotientHom χ |>.ker) |>.ne'
  simp

theorem dualScalar_ne_zero (N : ℕ) [NeZero N] : HeckeTheta.dualScalar N ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr <| NeZero.pos N
  unfold HeckeTheta.dualScalar
  apply mul_ne_zero <;> apply Complex.ofReal_ne_zero.mpr
  · positivity
  positivity

variable (χ : Character)

theorem principal_dual_constant_ne_zero (hχ : χ.residue = 1) :
    (HeckeTheta.pair <| coefficients χ).g₀ ≠ 0 := by
  rw [HeckeTheta.pair_g₀]
  exact mul_ne_zero (mul_ne_zero (by norm_num) <| dualScalar_ne_zero χ.period)
    <| coefficients_sum_ne_zero_of_principal χ hχ

def regularizedL (s : ℂ) : ℂ :=
  HeckeTheta.regularizedLatticeL (coefficients χ) s / 6

theorem regularizedL_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularizedL χ s = (s - 1) * LFunction χ s := by
  unfold regularizedL LFunction continuedLattice
  rw [HeckeTheta.regularizedLatticeL_eq _ h0 h1]
  ring

theorem regularizedL_at_one :
    regularizedL χ 1 = (Real.pi : ℂ) * (HeckeTheta.pair <| coefficients χ).g₀ / 6 := by
  simp [regularizedL, HeckeTheta.regularizedLatticeL, HeckeTheta.regularizedCompleted]

theorem regularizedL_ne_zero_at_one (hχ : χ.residue = 1) :
    regularizedL χ 1 ≠ 0 := by
  rw [regularizedL_at_one]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    <| principal_dual_constant_ne_zero χ hχ) <| by norm_num

theorem regularizedL_differentiableAt {s : ℂ} (h0 : s ≠ 0) :
    DifferentiableAt ℂ (regularizedL χ) s :=
  HeckeTheta.regularizedLatticeL_differentiableAt _ h0 |>.div_const 6

theorem regularizedL_ne_zero (hχ : χ.residue = 1) {s : ℂ}
    (hs : HeckeZeroSupremum.beta < s.re) : regularizedL χ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst s
    exact regularizedL_ne_zero_at_one χ hχ
  have h0 : s ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re] at hs
    linarith [HeckeZeroSupremum.half_le_beta]
  rw [regularizedL_eq χ h0 h1]
  exact mul_ne_zero (sub_ne_zero.mpr h1)
    <| HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt χ hs <| Or.inl h1

def reciprocal (s : ℂ) : ℂ :=
  if χ.residue = 1 then (s - 1) / regularizedL χ s else (LFunction χ s)⁻¹

theorem reciprocal_eq_inv {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    reciprocal χ s = (LFunction χ s)⁻¹ := by
  unfold reciprocal
  split_ifs
  · rw [regularizedL_eq χ h0 h1, div_mul_eq_div_div,
      div_self <| sub_ne_zero.mpr h1, one_div]
  · rfl

theorem reciprocal_principal_one (hχ : χ.residue = 1) :
    reciprocal χ 1 = 0 := by simp [reciprocal, hχ]

theorem reciprocal_differentiableAt {s : ℂ}
    (hs : HeckeZeroSupremum.beta < s.re) : DifferentiableAt ℂ (reciprocal χ) s := by
  have h0 : s ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re] at hs
    linarith [HeckeZeroSupremum.half_le_beta]
  by_cases hχ : χ.residue = 1
  · rw [show reciprocal χ = fun z => (z - 1) / regularizedL χ z by
        funext z
        simp [reciprocal, hχ]]
    exact differentiableAt_id.sub_const 1 |>.div
      (regularizedL_differentiableAt χ h0) <| regularizedL_ne_zero χ hχ hs
  · rw [show reciprocal χ = fun z => (LFunction χ z)⁻¹ by
        funext z
        simp [reciprocal, hχ]]
    exact LFunction_differentiableAt χ h0 (Or.inr hχ) |>.inv
      <| HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt χ hs <| Or.inr hχ

end OAI.SevenEighths.HeckeReciprocal

namespace OAI.SevenEighths.HeckeReciprocalBound
open HeckeFamily

def bound (σ : ℝ) : ℝ :=
  ∑' I : Ideal O, ‖CubicEisenstein.fullIdealWeight (σ : ℂ) I‖

variable (χ : Character) {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re)
include hs

theorem normWeight_le_of_re_ge (I : Ideal O) :
    ‖CubicEisenstein.fullIdealWeight s I‖ ≤
      ‖CubicEisenstein.fullIdealWeight (σ : ℂ) I‖ := by
  by_cases hI : I = 0
  · simp [hI, CubicEisenstein.fullIdealWeight]
  · have hN : (1 : ℝ) ≤ Ideal.absNorm I := by
      exact_mod_cast (Nat.pos_of_ne_zero <| Ideal.absNorm_ne_zero_iff I |>.mpr <| Ring.HasFiniteQuotients.finiteQuotient hI)
    simp only [CubicEisenstein.fullIdealWeight, hI, ite_false]
    have hn := lt_of_lt_of_le zero_lt_one hN
    rw [show (Ideal.absNorm I : ℂ) = (𝒩 I : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hn,
      Complex.norm_cpow_eq_rpow_re_of_pos hn]
    exact Real.rpow_le_rpow_of_exponent_le hN <| neg_le_neg hs

include hσ in
theorem reciprocal_norm_le : ‖HeckeReciprocal.reciprocal χ s‖ ≤ bound σ := by
  have hs1 := hσ.trans_le hs
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs1
  have hsp : s ≠ 1 := by intro h; norm_num [h] at hs1
  rw [HeckeReciprocal.reciprocal_eq_inv χ hs0 hsp, LFunction_eq_series χ hs1,
    ← IdealEuler.inverseSeries_eq_inv _ (idealCoeff_norm_le_one χ) s hs1]
  have hsum := IdealEuler.inverse_summable_norm (idealCoeff χ)
    (idealCoeff_norm_le_one χ) s hs1
  apply norm_tsum_le_tsum_norm hsum |>.trans
  apply Summable.tsum_le_tsum _ hsum
    <| CubicEisenstein.fullIdealWeight_summable_norm (σ : ℂ) <| by simpa using hσ
  intro I
  change ‖(UniqueFactorizationMonoid.moebius I : ℂ) *
    (idealCoeff χ I * CubicEisenstein.fullIdealWeight s I)‖ ≤ _
  rw [norm_mul, norm_mul]
  exact le_trans (by
      apply mul_le_of_le_one_left (by positivity)
        (CubicEisenstein.norm_ideal_moebius_le_one I) |>.trans
      exact mul_le_of_le_one_left (norm_nonneg _) <| idealCoeff_norm_le_one χ I)
    <| normWeight_le_of_re_ge hs I

end OAI.SevenEighths.HeckeReciprocalBound
