module

public import OAI.NumberTheory.PrimeGaps.AdditiveSieve
public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

namespace OAI.LargePrimeGaps

open scoped ComplexConjugate

noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)

theorem conj_character_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u) = χ (u.val⁻¹) := by
  change star (χ (u : ZMod q)) = _
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

theorem inner_characterUnitVector {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v) = if u = v then (q.totient : ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, characterUnitVector, conj_character_unit]
  simp_rw [mul_comm (a := (_ : DirichletCharacter ℂ q) v)]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]

theorem character_transform_bound {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, f u * χ u‖ ^ 2) ≤
      (q.totient : ℝ) * (∑ u : (ZMod q)ˣ, ‖f u‖ ^ 2) := by
  classical
  have hv : ∀ u : (ZMod q)ˣ, (∑ v : (ZMod q)ˣ,
      ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖) = (q.totient : ℝ) := fun u => by
    simp [inner_characterUnitVector, apply_ite norm]
  have h := norm_sum_smul_sq_le_gram Finset.univ (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [← Finset.sum_mul, mul_comm, EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, characterUnitVector, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using h

end OAI.LargePrimeGaps
