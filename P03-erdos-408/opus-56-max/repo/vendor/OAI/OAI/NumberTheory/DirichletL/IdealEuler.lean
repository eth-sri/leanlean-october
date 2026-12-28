module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.IdealCharacter

@[expose] public section

namespace OAI.SevenEighths.IdealEuler

open ActualEisensteinCubic UniqueFactorizationMonoid

open CompletedGauss (MulFiber mulFiber_moebius_sum)

open SmoothMobiusCorrection (PrimeIdeal)

open scoped Classical

noncomputable section

def normWeight (s : ℂ) : Ideal O →*₀ ℂ where
  toFun := CubicEisenstein.fullIdealWeight s
  map_zero' := by simp [CubicEisenstein.fullIdealWeight]
  map_one' := by simp [CubicEisenstein.fullIdealWeight]
  map_mul' I J := by
    by_cases hI : I = 0
    · simp [CubicEisenstein.fullIdealWeight, hI]
    by_cases hJ : J = 0
    · simp [CubicEisenstein.fullIdealWeight, hJ]
    simp only [CubicEisenstein.fullIdealWeight, hI, hJ, mul_ne_zero hI hJ,
      ite_false, map_mul, Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow _ _ _

section
variable (a : Ideal O →*₀ ℂ)

section
variable (s : ℂ)

def weighted : Ideal O →*₀ ℂ where
  toFun I := a I * normWeight s I
  map_zero' := by grind
  map_one' := by grind
  map_mul' I J := by grind

def series  := ∑' I : Ideal O, weighted a s I

def inverseSeries  :=
  ∑' I : Ideal O, moebius I * weighted a s I

end

section
variable (ha : ∀ I, ‖a I‖ ≤ 1) (s : ℂ) (hs : 1 < s.re)
include ha hs

theorem weighted_summable_norm : Summable (fun I => ‖weighted a s I‖) := by
  apply (CubicEisenstein.fullIdealWeight_summable_norm s hs).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro I
  change ‖a I * CubicEisenstein.fullIdealWeight s I‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha I)

theorem inverse_summable_norm :
    Summable (fun I => ‖ moebius I * weighted a s I‖) := by
  apply (weighted_summable_norm a ha s hs).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro I
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (CubicEisenstein.norm_ideal_moebius_le_one I)

theorem inverseSeries_mul_series : inverseSeries a s * series a s = 1 := by
  let f := weighted a s
  let F : Ideal O × Ideal O → ℂ := fun p => (moebius p.1 : ℂ) * f (p.1 * p.2)
  have hfiber (B : Ideal O) : ∑' p : MulFiber B, F p.1 = if B = 1 then 1 else 0 := by
    by_cases hB : B = 0
    · subst B
      have hz (p : MulFiber 0) : F p.1 = 0 := by grind
      simp only [hz, tsum_zero, zero_ne_one, ite_false]
    · calc
        _ = (∑' p : MulFiber B, (moebius p.1.1 : ℂ)) * f B := by
          rw [← tsum_mul_right]
          grind
        _ = _ := by
          rw [mulFiber_moebius_sum B hB]
          grind
  have hsum := (show Summable F by
      apply ((inverse_summable_norm a ha s hs).mul_norm (weighted_summable_norm a ha s hs)).of_norm.congr
      grind).hasSum.tsum_fiberwise (fun p => p.1 * p.2)
  change HasSum (fun B => ∑' p : MulFiber B, F p.1) (∑' p, F p) at hsum
  simp_rw [hfiber] at hsum
  calc
    _ = _ :=
      tsum_mul_tsum_of_summable_norm (inverse_summable_norm a ha s hs)
        (weighted_summable_norm a ha s hs)
    _ = ∑' p, F p := by
      apply tsum_congr
      grind
    _ = 1 := by simpa using hsum.tsum_eq.symm

theorem series_ne_zero : series a s ≠ 0 := by
  intro hz
  have h := inverseSeries_mul_series a ha s hs
  grind

theorem inverseSeries_eq_inv : inverseSeries a s = (series a s)⁻¹ := by
  grind [inverseSeries_mul_series]

end

end

theorem primeValueHom_eq (f : Ideal O →*₀ ℂ) : CanonicalRowCompletion.primeValueHom f = f := by
  ext I
  by_cases hI : I = 0
  · grind
  · change (if I = 0 then 0 else ((normalizedFactors I).map f).prod) = f I
    simp only [hI, ite_false]
    rw [← map_multiset_prod, prod_normalizedFactors_eq hI, normalize_eq]

section
variable (a : Ideal O →*₀ ℂ) (ha : ∀ I, ‖a I‖ ≤ 1) (s : ℂ)
include ha

theorem prime_summable_norm (hs : 1 < s.re) : Summable (fun P : PrimeIdeal => ‖weighted a s P.val‖) :=
  (weighted_summable_norm a ha s hs).comp_injective Subtype.val_injective

section
variable (hs : 0 < s.re) (P : PrimeIdeal)
include hs

theorem prime_norm_lt_one : ‖weighted a s P.val‖ < 1 := by
  change ‖a P.val * CubicEisenstein.fullIdealWeight s P.val‖ < 1
  simp only [CubicEisenstein.fullIdealWeight, P.property.ne_zero, ite_false, norm_mul]
  change ‖a P.val‖ * ‖SmoothMobiusCorrection.primeNormPower P s‖ < 1
  rw [SmoothMobiusCorrection.norm_primeNormPower]
  apply (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (ha P.val)).trans_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by have h := SmoothMobiusCorrection.prime_norm_two_le P
        exact_mod_cast by omega) (by linarith)

theorem local_factor_ne_zero : 1 - weighted a s P.val ≠ 0 :=
  SmoothMobiusCorrection.one_sub_ne_zero (prime_norm_lt_one a ha s hs P)

end

section
variable (hs : 1 < s.re)
include hs

theorem euler_hasProd :
    HasProd (fun P : PrimeIdeal => (1 - weighted a s P.val)⁻¹) (series a s) := by
  have heq : ∏' P : PrimeIdeal, (1 - weighted a s P.val) = (series a s)⁻¹ :=
    (show inverseSeries a s = ∏' P : PrimeIdeal, (1 - weighted a s P.val) by
        have h := show ∑' I : Ideal ActualEisensteinCubic.O, OAI.SmoothMobiusCorrection.mobiusPrimeCoeff (weighted a s) I = ∏' P : PrimeIdeal, (1-(weighted a s) P.val) by
            rw [OAI.SmoothMobiusCorrection.mobiusPrimeCoeff_tsum]
            have hs : Summable (fun P : PrimeIdeal => ‖-(weighted a s) P.val‖) := by simpa using prime_summable_norm a ha s hs
            simpa only [sub_eq_add_neg] using
              (tprod_one_add (summable_finsetProd_of_summable_norm hs)).symm
        simpa only [SmoothMobiusCorrection.mobiusPrimeCoeff, primeValueHom_eq, inverseSeries] using h).symm.trans (inverseSeries_eq_inv a ha s hs)
  simpa only [heq, inv_inv] using (show Multipliable (fun P : PrimeIdeal => 1 - weighted a s P.val) by
      simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable
        (by
          simpa  using prime_summable_norm a ha s hs)).hasProd.inv₀ (by
              rw [heq]
              exact inv_ne_zero (series_ne_zero a ha s hs))

theorem series_euler :
    series a s = ∏' P : PrimeIdeal, (1 - weighted a s P.val)⁻¹ :=
  (euler_hasProd a ha s hs).tprod_eq.symm

end

end

section
variable (S : Finset PrimeIdeal) (a : Ideal O →*₀ ℂ)

def deletePrimes  :=
  CanonicalRowCompletion.primeValueHom
    (fun I => if I ∈ S.image Subtype.val then 0 else a I)

theorem deletePrimes_prime (P) :
    deletePrimes S a P.val = if P ∈ S then 0 else a P.val := by
  have hmem : P.val ∈ S.image Subtype.val ↔ P ∈ S := by
    grind
  change CanonicalRowCompletion.primeValueHom _ P.val = _
  rw [CanonicalRowCompletion.primeValueHom_prime _ _ P.property]
  grind

theorem deletePrimes_apply (I) :
    deletePrimes S a I = if ∀ P ∈ S, ¬P.val ∣ I then a I else 0 := by
  by_cases ho : ∀ P ∈ S, ¬P.val ∣ I
  · rw [ite_eq_left ho]
    by_cases hI : I = 0
    · grind
    · change (if I = 0 then 0 else
        ((normalizedFactors I).map (fun J => if J ∈ S.image Subtype.val then 0 else a J)).prod) = a I
      simp only [hI, ite_false]
      rw [show (normalizedFactors I).map (fun J => if J ∈ S.image Subtype.val then 0 else a J) = (normalizedFactors I).map a by
          apply Multiset.map_congr rfl
          intro J hJ
          have hnot : J ∉ S.image Subtype.val := by
            intro hmem
            obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hmem
            exact ho P hP (dvd_of_mem_normalizedFactors hJ)
          grind, ← map_multiset_prod, prod_normalizedFactors_eq hI, normalize_eq]
  · simp only [ho, ite_false]
    push Not at ho
    obtain ⟨P, hPS, J, hJ⟩ := ho
    grind [deletePrimes_prime]

end

theorem deletePrimes_primeSet_apply (M) (hM : M ≠ 0)
    (a) (I) :
    deletePrimes (SmoothMobiusCorrection.primeSet M) a I =
      if IsCoprime I M then a I else 0 := by
  by_cases hI : I = 0
  · grind
  have heq : (∀ P ∈ SmoothMobiusCorrection.primeSet M, ¬P.val ∣ I) ↔ IsCoprime I M := by
    rw [← IdealCoprimeSieveOperator.primeSupport_disjoint_iff hI hM]
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro P hPI hPM
      have hp : Prime P := IdealMobiusDivisorSum.support_prime hPM
      exact h ⟨P, hp⟩ (SmoothMobiusCorrection.mem_primeSet M ⟨P, hp⟩ |>.mpr hPM)
        (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hPI))
    · intro h P hPM hPI
      exact Finset.disjoint_left.mp h
        (Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff hI).mpr ⟨P.property, hPI⟩))
        ((SmoothMobiusCorrection.mem_primeSet M P).mp hPM)
  simpa only [heq] using deletePrimes_apply (SmoothMobiusCorrection.primeSet M) a I

theorem series_deletePrimes (S) (a)
    (ha : ∀ I, ‖a I‖ ≤ 1) (s) (hs : 1 < s.re) :
    series (deletePrimes S a) s =
      series a s * ∏ P ∈ S, (1 - weighted a s P.val) := by
  have hlocal (P : PrimeIdeal) :
      (1 - weighted (deletePrimes S a) s P.val)⁻¹ =
        (1 - weighted a s P.val)⁻¹ * if P ∈ S then 1 - weighted a s P.val else 1 := by
    change (1 - deletePrimes S a P.val * normWeight s P.val)⁻¹ = _
    rw [deletePrimes_prime]
    by_cases hP : P ∈ S
    · grind [local_factor_ne_zero]
    · simp only [hP, ite_false, mul_one]
      rfl
  rw [series_euler _ (by
      apply CanonicalRowCompletion.primeValueHom_norm_le_one
      intro I
      split_ifs
      · simp
      grind) s hs,
    series_euler a ha s hs]
  simp_rw [hlocal]
  rw [(euler_hasProd a ha s hs).multipliable.tprod_mul (by
      apply multipliable_of_hasFiniteMulSupport
      apply S.finite_toSet.subset
      intro P hP
      by_contra hPS
      exact hP (by grind))]
  congr 1
  rw [tprod_eq_prod (s := S) (fun P hP => by grind)]
  simp
