module

public import OAI.NumberTheory.DirichletL.Hecke.PrincipalStrip

@[expose] public noncomputable section

namespace OAI

open Set

open scoped Classical

namespace SevenEighths.HeckeLogarithmicInput

open HeckeFamily

section
variable (η : Character)

def regular (s)  :=
  if η.residue = 1 then HeckePrincipalStrip.sourceNormalized η s else LFunction η s

theorem regular_eq_nonprincipal (hη : η.residue ≠ 1) :
    regular η = LFunction η := by funext s; simp [regular, hη]

theorem regular_ne_zero {s }
    (hs : HeckeZeroSupremum.beta < s.re) : regular η s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith [HeckeZeroSupremum.half_le_beta]
  by_cases hη : η.residue = 1
  · simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized]
    apply div_ne_zero _ (by
        intro h
        have he := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
        linarith)
    by_cases h1 : s = 1
    · subst s; exact HeckeOrigin.poleRemoved_one_ne_zero η hη
    · rw [HeckeOrigin.poleRemoved_eq η (by
        intro h
        simp [h] at hs0) h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1)
        (HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt η hs (Or.inl h1))
  · rw [regular_eq_nonprincipal η hη]
    exact HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt η hs (Or.inr hη)

end

theorem principal_regular_factor_bound {s : ℂ} (hs : 0 ≤ s.re) :
    ‖s-1‖ ≤ ‖s+1‖ := by
  have he : ‖s+1‖^2 - ‖s-1‖^2 = 4*s.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  nlinarith [norm_nonneg (s+1)]

theorem regular_norm_le (η) {σ } (hσ : 1 < σ)
    {s } (hs : σ ≤ s.re) : ‖regular η s‖ ≤ HeckeReciprocalBound.bound σ := by
  by_cases hη : η.residue = 1
  · simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized,
      HeckeOrigin.poleRemoved_eq η (show s ≠ 0 by
          intro h
          simp [h] at hs
          linarith) (show s ≠ 1 by
          intro h
          simp [h] at hs
          linarith), norm_div, norm_mul]
    apply le_trans _ (HeckeStripActual.LFunction_norm_le η hσ hs)
    apply (div_le_iff₀ (by
        have hr := Complex.re_le_norm (s+1)
        simp only [Complex.add_re, Complex.one_re] at hr
        linarith)).mpr
    nlinarith [principal_regular_factor_bound  (by linarith), norm_nonneg (LFunction η s)]
  · rw [regular_eq_nonprincipal η hη]
    exact HeckeStripActual.LFunction_norm_le η hσ hs

def uniformConstant  :=
  108*((1+HeckeStrip.leftConstant)*HeckeReciprocalBound.bound (11/10))

theorem uniformConstant_nonneg : 0 ≤ uniformConstant := by
  have hc := HeckeStrip.leftConstant_pos
  have hD : 0 ≤ HeckeReciprocalBound.bound (11/10) := tsum_nonneg (fun _ => norm_nonneg _)
  unfold uniformConstant
  positivity

variable (η : Character)

theorem modulus_norm_ge_one : 1 ≤ (η.modulus.absNorm : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot)

variable (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue)
include hp

theorem regular_strip_bound (z)
    (hz : z ∈ HeckeStrip.closedStrip) :
    ‖regular η z‖ ≤ uniformConstant * η.modulus.absNorm ^(3/5 : ℝ) *
      (3+|z.im|)^2 := by
  by_cases hη : η.residue = 1
  · simpa only [regular, ite_eq_left hη, uniformConstant] using
      HeckePrincipalStrip.uniform_source_normalized_strip_bound η hp z hz
  · rw [regular_eq_nonprincipal η hη]
    apply (show ‖LFunction η z‖ ≤ 36 * ((1 + HeckeStrip.leftConstant) * HeckeReciprocalBound.bound (11/10)) * (η.modulus.absNorm : ℝ) ^ (3/5 : ℝ) * (3 + |z.im|)^2 by
        have h := HeckeStripActual.uniform_strip_bound (OAI.SevenEighths.HeckePresentation.generator η) (OAI.SevenEighths.HeckePresentation.principalResidue η)
          (OAI.SevenEighths.HeckePresentation.principalResidue_unit η) (OAI.SevenEighths.HeckePresentation.principalResidue_primitive η hp) (OAI.SevenEighths.HeckePresentation.principalResidue_ne_one η hη) z hz
        change ‖LFunction (OAI.SevenEighths.HeckePresentation.principalCharacter η) z‖ ≤ _ at h
        rw [OAI.SevenEighths.HeckePresentation.LFunction_principalCharacter η hη z] at h
        simpa only [HeckeStripActual.conductor, OAI.SevenEighths.HeckePresentation.span_generator] using h).trans
    have hc := HeckeStrip.leftConstant_pos
    have hD : 0 ≤ HeckeReciprocalBound.bound (11/10) := tsum_nonneg (fun _ => norm_nonneg _)
    unfold uniformConstant
    gcongr ; norm_num

theorem regular_right_growth {z }
    (hz : -(1/10) ≤ z.re) :
    ‖regular η z‖ ≤ uniformConstant * η.modulus.absNorm ^(3/5 : ℝ) *
      (3+|z.im|)^2 := by
  by_cases hright : z.re ≤ 11/10
  · exact regular_strip_bound η hp z ⟨hz, hright⟩
  · apply (regular_norm_le η (by norm_num) (le_of_not_ge hright)).trans
    have hD : 0 ≤ HeckeReciprocalBound.bound (11/10) := tsum_nonneg (fun _ => norm_nonneg _)
    have hc := HeckeStrip.leftConstant_pos
    have hQ : 1 ≤ (η.modulus.absNorm : ℝ)^(3/5 : ℝ) :=
      Real.one_le_rpow (modulus_norm_ge_one η) (by norm_num)
    exact (show HeckeReciprocalBound.bound (11/10) ≤ uniformConstant by
        unfold uniformConstant
        nlinarith).trans ((le_mul_of_one_le_right uniformConstant_nonneg hQ).trans
      (le_mul_of_one_le_right (mul_nonneg uniformConstant_nonneg (by linarith : 0 ≤ (η.modulus.absNorm : ℝ)^(3/5 : ℝ))) (by nlinarith [abs_nonneg z.im])))
