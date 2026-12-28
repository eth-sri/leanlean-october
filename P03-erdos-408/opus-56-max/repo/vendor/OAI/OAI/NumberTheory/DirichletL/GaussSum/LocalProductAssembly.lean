module

public import OAI.NumberTheory.DirichletL.Cusp.MatrixPhases
public import OAI.NumberTheory.DirichletL.GaussSum.SexticNormalization

@[expose] public noncomputable section

namespace OAI

open Real

open scoped Classical

namespace ActualEisensteinCubic

theorem canonicalSextic_inverse_eq_conj_on_units (P : Ideal O)
    [P.IsMaximal] (hgood : lambda ∉ P) (u : (O ⧸ P)ˣ) :
    (canonicalSextic P hgood u)⁻¹ =
      star (canonicalSextic P hgood u) := by
  let χ := canonicalSextic P hgood
  exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (by rw [← χ.pow_apply_coe 6 u, canonicalSextic_pow_six P hgood, MulChar.one_apply_coe]) (by decide))

end ActualEisensteinCubic

namespace FourierBridge

theorem logPhase_norm (t y) : ‖logPhase t y‖ = 1 := by
  simpa [logPhase] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t * y)

theorem logPhase_continuous_left (y) :
    Continuous (fun t => logPhase t y) := by
  unfold logPhase
  fun_prop

end FourierBridge

namespace ActualEisensteinCubic

theorem canonicalSextic_sixth_power_mask (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (a) :
    canonicalSextic P hgood (Ideal.Quotient.mk P (a ^ 6)) =
      if a ∈ P then 0 else 1 := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  rw [map_pow, ShortDraftSextic.sextic_power_is_unit_mask
    (canonicalSextic P hgood) (canonicalSextic_pow_six P hgood)]
  by_cases ha : a ∈ P
  · simp [ha, isUnit_iff_ne_zero, Ideal.Quotient.eq_zero_iff_mem]
  · simp [ha, isUnit_iff_ne_zero, Ideal.Quotient.eq_zero_iff_mem]
