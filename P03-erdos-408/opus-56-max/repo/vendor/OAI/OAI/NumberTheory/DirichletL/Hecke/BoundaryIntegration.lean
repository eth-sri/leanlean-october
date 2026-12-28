module

public import OAI.NumberTheory.DirichletL.Hecke.Boundary
public import OAI.NumberTheory.DirichletL.Hecke.Euler
public import OAI.NumberTheory.DirichletL.Hecke.Operations

public section

namespace OAI.SevenEighths.HeckeFamily

variable (χ : Character)

theorem LFunction_boundary_ne_zero (t : ℝ)
    (hpole : t ≠ 0 ∨ χ.residue ≠ 1)
    (hsquare : t ≠ 0 ∨ χ.residue ^ 2 ≠ 1) :
    LFunction χ (1 + Complex.I * t) ≠ 0 := by
  let : Finite (O ⧸ χ.modulus) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  have h1 (t : ℝ) (ht : t ≠ 0) : 1 + Complex.I * t ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      zero_add] at hi
    exact ht hi
  have h0 (t : ℝ) : 1 + Complex.I * t ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  apply HeckeBoundary.residue_boundary_ne_zero_of_series_eq χ.modulus χ.residue
    χ.unit_trivial (LFunction χ) (LFunction (χ.power 2))
    (fun s hs => LFunction_eq_series χ hs)
    (fun s hs => LFunction_eq_series (χ.power 2) hs) t
  · apply LFunction_differentiableAt χ (h0 t)
    grind
  · rw [show 1 + 2 * Complex.I * t = 1 + Complex.I * (2 * t : ℝ) by
        push_cast
        ring]
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    apply LFunction_differentiableAt (χ.power 2) (h0 _)
    rcases hsquare with ht | hsq
    · grind
    · exact Or.inr hsq

theorem LFunction_ne_zero_of_one_le_re {s }
    (hs : 1 ≤ s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) : LFunction χ s ≠ 0 := by
  rcases eq_or_lt_of_le hs with h | h
  · have hs := h.symm
    have heq : s = 1 + Complex.I * s.im := by
      apply Complex.ext <;> simp [hs]
    by_cases ht : s.im = 0
    · have hs1 : s = 1 := by rw [heq, ht]; simp
      subst s
      have hχ := (hpole.resolve_left (not_not.mpr rfl))
      by_cases hquad : χ.residue ^ 2 = 1
      · let : Finite (O ⧸ χ.modulus) :=
          Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
        exact OAI.SevenEighths.HeckeBoundary.quadratic_one_ne_zero_of_regularized_zeta χ.modulus χ.residue χ.unit_trivial hquad (LFunction χ) OAI.SevenEighths.HeckeBoundary.regularizedIdealZeta (LFunction_entire_nonprincipal χ hχ)
            OAI.SevenEighths.HeckeBoundary.regularizedIdealZeta_differentiable (fun s hs => LFunction_eq_series χ hs) OAI.SevenEighths.HeckeBoundary.regularizedIdealZeta_eq _
            OAI.SevenEighths.HeckeBoundary.regularizedIdealZeta_neg_two
      · simpa  using
          LFunction_boundary_ne_zero χ 0 (Or.inr hχ) (Or.inr hquad)
    grind [LFunction_boundary_ne_zero]
  · exact LFunction_ne_zero_of_one_lt_re χ h
