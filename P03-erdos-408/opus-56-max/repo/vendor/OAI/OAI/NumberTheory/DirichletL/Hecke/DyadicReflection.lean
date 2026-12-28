module

public import OAI.NumberTheory.DirichletL.Hecke.Presentation
public import OAI.NumberTheory.DirichletL.Hecke.DyadicBounded

public section

namespace OAI.SevenEighths.HeckeDyadicReflection

open HeckeFamily HeckePrimitive HeckeStripActual

variable (c : O) [NeZero c]

theorem functional_equation (χ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk (Ideal.span {c}) u)=1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ) (hχ : χ≠1)
    {s } (hs : s.re<1) :
    LFunction (character c χ hu) s = TraceCharacter.normalizedGauss c χ *
      HeckeStrip.completionScale (conductor c) ^(1-2*s) *
      (Complex.Gamma (1-s)/Complex.Gamma s) *
      LFunction (character c χ⁻¹ (inverse_unit_trivial c χ hu)) (1-s) := by
  by_cases h0 : s=0
  · subst s
    rw [LFunction_eq_uncompleted c χ hu hp hχ]
    simp
  have h1 : s≠1 := by intro h; norm_num [h] at hs
  have hs0 : 1-s≠0 := by positivity
  have hs1 : 1-s≠1 := by grind
  have he := completedL_functional_equation c χ hu hp hs0 hs1
  rw [sub_sub_cancel] at he
  rw [LFunction_eq_uncompleted c χ hu hp hχ,he,
    completedL_eq_standard c χ⁻¹ (inverse_unit_trivial c χ hu) hp.inv hs0 hs1 (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))]
  have hpow : (HeckeStrip.completionScale (conductor c) : ℂ)^(-s)*
      HeckeStrip.completionScale (conductor c) ^(1-s)=
      HeckeStrip.completionScale (conductor c) ^(1-2*s) := by
    rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (HeckeStrip.completionScale_pos _
          (lt_of_lt_of_le zero_lt_one (conductor_ge_one c))).ne')]
    congr 1
    ring
  grind

theorem completionScale_rpow_le {Q x : ℝ} (hQ : 0<Q) (hx : 0≤x) :
    HeckeStrip.completionScale Q ^ x≤Q^(x/2) := by
  have hs3 : Real.sqrt 3≤2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  calc
    _ ≤ _ := Real.rpow_le_rpow
      (HeckeStrip.completionScale_pos Q hQ).le (show HeckeStrip.completionScale Q≤Real.sqrt Q by
          unfold HeckeStrip.completionScale
          rw [Real.sqrt_mul (by norm_num)]
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith [Real.sqrt_nonneg Q,Real.pi_gt_three]) hx
    _ = _ := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hQ.le]
      congr 1
      ring
