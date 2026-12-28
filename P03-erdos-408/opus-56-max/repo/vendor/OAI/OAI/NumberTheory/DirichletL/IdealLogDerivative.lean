module

public import OAI.NumberTheory.DirichletL.Hecke.Boundary
public import OAI.NumberTheory.DirichletL.IdealMangoldt

@[expose] public section

namespace OAI.SevenEighths.IdealLogDerivative

open ActualEisensteinCubic IdealEuler

open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)

open scoped Classical

noncomputable section

def coeff (a : Ideal O →*₀ ℂ) (n)  :=
  ShortDraftHeckeBridge.normFiberCoeff (fun I => IdealMangoldt.value I * a I) n

theorem sum_value_prime_pow (P : Ideal O) (hP : Prime P) (k : ℕ) :
    ∑ D ∈ idealDivisors (P ^ k), (IdealMangoldt.value D : ℂ) =
      k * (Real.log (Ideal.absNorm P) : ℂ) := by
  rw [OAI.SevenEighths.HeckeBoundary.idealDivisors_prime_pow P hP k, Finset.sum_image]
  · induction k with
    | zero => simp only [Nat.zero_add, Finset.sum_range_one, pow_zero,
        IdealMangoldt.value_one, Complex.ofReal_zero, Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, IdealMangoldt.value_pow hP (Nat.succ_pos k)]
      push_cast
      ring
  · exact fun i _ j _ hij => pow_injective_of_not_isUnit hP.not_isUnit hP.ne_zero hij

theorem value_le_log_norm (B) :
    IdealMangoldt.value B ≤ Real.log (Ideal.absNorm B) := by
  by_cases h : IsPrimePow B
  · obtain ⟨P, k, hP, hk, rfl⟩ := h
    rw [IdealMangoldt.value_pow hP hk, map_pow, Nat.cast_pow, Real.log_pow]
    apply le_mul_of_one_le_left
    · exact Real.log_natCast_nonneg _
    · exact_mod_cast hk
  · rw [IdealMangoldt.value, ite_eq_right h]
    exact Real.log_natCast_nonneg _

variable (a : Ideal O →*₀ ℂ)

section
variable (s : ℂ) (B : Ideal O)

theorem weighted_eq_term :
    weighted a s B = LSeries.term (fun _ => a B) s (Ideal.absNorm B) := by
  by_cases hB : B = 0
  · subst B
    simp only [map_zero, LSeries.term_zero]
  · change a B * CubicEisenstein.fullIdealWeight s B = _
    simp only [CubicEisenstein.fullIdealWeight, hB, ite_false,
      LSeries.term_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hB), Complex.cpow_neg, div_eq_mul_inv]

theorem weighted_hasDerivAt :
    HasDerivAt (fun z => weighted a z B)
      (-(Real.log (Ideal.absNorm B) * weighted a s B)) s := by
  simp_rw [weighted_eq_term]
  convert LSeries.hasDerivAt_term (fun _ => a B) (Ideal.absNorm B) s using 1
  by_cases hn : Ideal.absNorm B = 0
  · simp only [hn, LSeries.term_zero, mul_zero]
  · simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, Complex.natCast_log,
      mul_div_assoc]

end

variable (ha : ∀ I, ‖a I‖ ≤ 1)
include ha

section
variable (s : ℂ) (hs : 1 < s.re)
include hs

theorem log_weighted_hasSum :
    HasSum (fun B => Real.log (Ideal.absNorm B) * weighted a s B)
      (-deriv (series a) s) := by
  obtain ⟨x, hx, hxs⟩ := exists_between hs
  have hd (B : Ideal O) : DifferentiableOn ℂ (fun z => weighted a z B) {z : ℂ | x < z.re} :=
    fun z _ => (weighted_hasDerivAt a z B).differentiableAt.differentiableWithinAt
  have hbound (B : Ideal O) (z : ℂ) (hz : z ∈ {z : ℂ | x < z.re}) :
      ‖weighted a z B‖ ≤ ‖weighted a x B‖ := by
    simp only [weighted_eq_term]
    exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hz.le) _
  have H := Complex.hasSum_deriv_of_summable_norm (weighted_summable_norm a ha x (by simpa using hx)) hd (isOpen_lt continuous_const Complex.continuous_re) hbound hxs
  simp_rw [(weighted_hasDerivAt a s _).deriv] at H
  unfold IdealEuler.series
  simpa  using H.neg

theorem mangoldt_weighted_summable_norm :
    Summable (fun B => ‖ IdealMangoldt.value B * weighted a s B‖) := by
  apply (log_weighted_hasSum a ha s hs).summable.norm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro B
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (IdealMangoldt.value_nonneg B), abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (value_le_log_norm B) (norm_nonneg _)

theorem mangoldt_series_eq_LSeries :
    ∑' B : Ideal O, IdealMangoldt.value B * weighted a s B = LSeries (coeff a) s := by
  have H := (mangoldt_weighted_summable_norm a ha s hs).of_norm.hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n : ℕ => ∑' B : {B : Ideal O // Ideal.absNorm B = n},
    (IdealMangoldt.value B.val : ℂ) * weighted a s B.val) _ at H
  have hf (n : ℕ) : ∑' B : {B : Ideal O // Ideal.absNorm B = n},
      (IdealMangoldt.value B.val : ℂ) * weighted a s B.val = LSeries.term (coeff a) s n := by
    unfold coeff
    simpa only [weighted, normWeight,
      MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, mul_assoc]
      using SmoothMobiusCorrection.idealDirichlet_fiber
        (fun B => IdealMangoldt.value B * a B) s n
  simp_rw [hf] at H
  exact H.tsum_eq.symm

theorem coeff_LSeries_eq_neg_logDeriv :
    LSeries (coeff a) s = -deriv (series a) s / series a s := by
  apply (eq_div_iff (series_ne_zero a ha s hs)).mpr
  let f := weighted a s
  let F : Ideal O × Ideal O → ℂ := fun p => (IdealMangoldt.value p.1 : ℂ) * f (p.1 * p.2)
  have hfiber (B : Ideal O) : ∑' p : CompletedGauss.MulFiber B, F p.val =
      Real.log (Ideal.absNorm B) * f B := by
    by_cases hB : B = 0
    · subst B
      have hz (p : CompletedGauss.MulFiber 0) : F p.val = 0 := by
        grind
      simp only [hz, tsum_zero, map_zero, mul_zero]
    · calc
        _ = (∑' p : CompletedGauss.MulFiber B, (IdealMangoldt.value p.val.1 : ℂ)) * f B := by
          rw [← tsum_mul_right]
          grind
        _ = _ := by rw [show ∑' p : CompletedGauss.MulFiber B, (IdealMangoldt.value p.val.1 : ℂ) = (Real.log (Ideal.absNorm B) : ℂ) by
            let e := CompletedGauss.mulFiberDivisorEquiv B hB
            calc
              _ = ∑' D : {D : Ideal O // D ∈ idealDivisors B}, (IdealMangoldt.value D.val : ℂ) :=
                e.tsum_eq (fun D => (IdealMangoldt.value D.val : ℂ))
              _ = ∑ D ∈ idealDivisors B, (IdealMangoldt.value D : ℂ) := by
                rw [tsum_fintype]
                exact (Finset.sum_subtype (idealDivisors B) (fun _ => Iff.rfl)
                  (fun D => (IdealMangoldt.value D : ℂ))).symm
              _ = _ := by
                  induction B using UniqueFactorizationMonoid.induction_on_coprime with
                  | h0 => grind
                  | h1 hunit =>
                    rw [isUnit_iff_eq_one.mp hunit, OAI.SevenEighths.HeckeBoundary.idealDivisors_one, Finset.sum_singleton]
                    simp only [IdealMangoldt.value_one, map_one, Nat.cast_one, Real.log_one]
                  | hpr k hP =>
                    rw [sum_value_prime_pow _ hP k, map_pow, Nat.cast_pow, Real.log_pow]
                    push_cast
                    rfl
                  | @hcp B C hBC ihB ihC =>
                    have hB0 := left_ne_zero_of_mul hB
                    have hC0 := right_ne_zero_of_mul hB
                    rw [show ∑ D ∈ idealDivisors (B * C), (IdealMangoldt.value D : ℂ) = ∑ D ∈ idealDivisors B, (IdealMangoldt.value D : ℂ) + ∑ D ∈ idealDivisors C, (IdealMangoldt.value D : ℂ) by
                        rw [QuadraticDivisorSplit.sum_divisors_coprime_product B C hB0 hC0 (by
                            apply Ideal.isCoprime_iff_sup_eq.mpr
                            apply Ideal.isUnit_iff.mp
                            exact hBC (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))]
                        calc
                          _ = ∑ D ∈ idealDivisors B, ∑ E ∈ idealDivisors C,
                              ((if E = 1 then (IdealMangoldt.value D : ℂ) else 0) +
                              if D = 1 then (IdealMangoldt.value E : ℂ) else 0) := by
                            apply Finset.sum_congr rfl
                            intro D hD
                            apply Finset.sum_congr rfl
                            intro E hE
                            rw [show IdealMangoldt.value (D * E) = (if E = 1 then IdealMangoldt.value D else 0) + if D = 1 then IdealMangoldt.value E else 0 by
                                have hBC := ((hBC.of_dvd_left ((mem_idealDivisors hB0).mp hD)).of_dvd_right ((mem_idealDivisors hC0).mp hE))
                                by_cases hB0 : D = 1
                                · subst D
                                  simp only [one_mul, IdealMangoldt.value_one, ite_self, ite_true, zero_add]
                                by_cases hC0 : E = 1
                                · grind
                                simp only [IdealMangoldt.value, show ¬IsPrimePow (D * E) by
                                    intro h
                                    exact (show D = 1 ∨ E = 1 by
                                        obtain ⟨P, k, hP, hk, heq⟩ := h
                                        obtain ⟨i, hi, hBi⟩ := (dvd_prime_pow hP k).mp
                                          (heq.symm ▸ dvd_mul_right D E)
                                        obtain ⟨j, hj, hCj⟩ := (dvd_prime_pow hP k).mp
                                          (heq.symm ▸ dvd_mul_left E D)
                                        have hB0 := associated_iff_eq.mp hBi
                                        have hC0 := associated_iff_eq.mp hCj
                                        by_cases hi0 : i = 0
                                        · left; simpa only [hi0, pow_zero] using hB0
                                        by_cases hj0 : j = 0
                                        · right; simpa only [hj0, pow_zero] using hC0
                                        exact (hP.not_isUnit (hBC (hB0 ▸ dvd_pow_self P hi0) (hC0 ▸ dvd_pow_self P hj0))).elim).elim hB0 hC0, hB0, hC0, ite_false, zero_add], Complex.ofReal_add]
                            split_ifs <;> rfl
                          _ = _ := by
                            simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel,
                              Finset.sum_ite_eq', ite_eq_left ((mem_idealDivisors hC0).mpr (one_dvd _)), ite_eq_left ((mem_idealDivisors hB0).mpr (one_dvd _)), Finset.sum_const_zero], ihB hB0, ihC hC0, map_mul, Nat.cast_mul,
                      Real.log_mul (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hB0)
                        (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hC0), Complex.ofReal_add]]
  have hsum := (show Summable F by
      apply ((mangoldt_weighted_summable_norm a ha s hs).mul_norm
            (weighted_summable_norm a ha s hs)).of_norm.congr
      grind).hasSum.tsum_fiberwise (fun p => p.1 * p.2)
  change HasSum (fun B => ∑' p : CompletedGauss.MulFiber B, F p.val) _ at hsum
  simp_rw [hfiber] at hsum
  calc
    _ = _ := by
      rw [mangoldt_series_eq_LSeries a ha s hs]
      rfl
    _ = _ :=
      tsum_mul_tsum_of_summable_norm (mangoldt_weighted_summable_norm a ha s hs)
        (weighted_summable_norm a ha s hs)
    _ = _ := by
      apply tsum_congr
      grind
    _ = _ := hsum.unique (log_weighted_hasSum a ha s hs)

end

theorem coeff_LSeries_eq_neg_logDeriv_of_eq (F)
    (hF : ∀ z, 1 < z.re → F z = series a z)
    (s) (hs : 1 < s.re) :
    LSeries (coeff a) s = -deriv F s / F s := by
  have hd : deriv F s = deriv (series a) s := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    grind
  grind [coeff_LSeries_eq_neg_logDeriv]
