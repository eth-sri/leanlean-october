/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.WeightedAuxiliary
import CCDN.AuxiliaryPolynomial.HypersurfaceNonabsoluteAuxiliary

/-! Use the entire homogeneous equation to pay for bad primes. In the
nonabsolute case there is even an auxiliary of degree `d` itself. -/

@[expose] public section
namespace CCDN
noncomputable section
open Real MvPolynomial

variable {n d t : ℕ}

abbrev degreeAllowance (n d : ℕ) (X : ℝ) :=
  auxiliaryConstant n * (d : ℝ) ^ (4-1/(n+1 : ℝ)) * X

lemma height_log_nonneg {m : ℕ} {f : MvPolynomial (Fin m) ℤ} (hf : f ≠ 0) :
    0 ≤ log (integerCoefficientHeight f) :=
  log_nonneg (by exact_mod_cast integerCoefficientHeight_pos f hf)

theorem full_auxiliary (f : MvPolynomial (Fin (n+3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (Int.castRingHom ℚ) f))
    {z : Fin t → IntPoint (n+3)} {B : ℝ} (hz : IsPrimitiveBoxZeroFamily f B z)
    {P : Finset ℕ} (hP : Congruences f z P)
    {X : ℝ} (hX : 1 ≤ X) (hsize : log B + logMod P ≤ degreeRoot n d * X)
    (hbase : AbsolutelyIrreducible f → (n+2 : ℝ)*log B + degreeRoot n d*(n+1 : ℝ)*
      (log (1+logMod P) - logMod P - log X) ≤ log (integerCoefficientHeight f) / (8*d)) :
    ∃ M : ℕ, (M : ℝ) ≤ degreeAllowance n d X ∧ ∃ g, IsPointAuxiliary f g M z := by
  by_cases habs : AbsolutelyIrreducible f
  · have hf0 := ne_zero_of_irreducible_map habs
    obtain ⟨bad,hbad,hc⟩ := charge_at_height f habs le_rfl hd (hf.totalDegree hf0)
      (K := 1) le_rfl (height_log_nonneg hf0) (by simp)
    obtain ⟨a,ha,hne,hgrid⟩ := choose_direction f hf hf0 hd le_rfl
    let b := log (integerCoefficientHeight f) / (8*d)
    refine weighted_auxiliary f hf hd hz hP hX hsize (K := 1) (b := b) ?_
      bad hbad (H := integerCoefficientHeight f) (ρ := 1) le_rfl hz.one_le_radius ?_
      (Equiv.refl _) a ha (.inl rfl) rfl hne hgrid
    · rw [log_one, zero_add]; unfold b; linarith only [hbase habs]
    · unfold b; rw [log_one,sub_zero] at hc ⊢
      field_simp at hc ⊢
      linarith only [hc]
  obtain ⟨g,h0,hg,hnd,hgzero⟩ := integer_nonabsolute_homogeneous_auxiliary f hf hd hir
    ((absolutelyIrreducibleRat_map_iff f).not.mpr habs)
  have hD : (d : ℝ) ≤ (d : ℝ) ^ (4-1/(n+1 : ℝ)) := le_rpow_four_sub_inv hd
  refine ⟨d,hD.trans ((le_mul_of_one_le_left (by positivity) (auxiliaryConstant_one_le n)).trans
    (le_mul_of_one_le_right (by have := auxiliaryConstant_pos n; positivity) hX)),g,h0,hg,?_,hnd⟩
  intro i
  apply Int.cast_injective (α := ℚ)
  change Int.castRingHom ℚ (eval (z i) g) = Int.castRingHom ℚ 0
  rw [map_eval, map_zero]
  apply hgzero
  rw [← map_eval, hz.eval_eq_zero, map_zero]

/-- No geometric irreducibility or height assumption on the plane equation. -/
theorem plane_forms_auxiliary (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (Int.castRingHom ℚ) f))
    {z : Fin t → IntPoint 3} {B : ℝ} (hz : IsPrimitiveBoxZeroFamily f B z) :
    ∃ M : ℕ, (M : ℝ) ≤ auxiliaryConstant 0 * (d : ℝ)^3 * B^(2/(d : ℝ)) ∧
      ∃ g, IsPointAuxiliary f g M z := by
  have hB := hz.one_le_radius
  have hB0 := zero_lt_one.trans_le hB
  have hP : Congruences f z ∅ := ⟨⟨0,by constructor <;> simp⟩,by simp⟩
  have hx := one_le_rpow hB (by positivity : 0 ≤ 2/(d : ℝ))
  have hs : log B + logMod ∅ ≤ degreeRoot 0 d * B^(2/(d : ℝ)) := by
    have h := log_le_self (show 0 ≤ B^(2/(d : ℝ)) by positivity)
    rw [log_rpow hB0] at h
    simp [logMod,degreeRoot]
    field_simp at h
    linarith [log_nonneg hB]
  have ha := full_auxiliary (n := 0) f hf hd hir hz hP hx hs (by
    intro _
    simp only [Nat.cast_zero,zero_add,degreeRoot,div_one,rpow_one,logMod,Finset.sum_empty,
      add_zero,log_one,sub_zero,mul_one,log_rpow hB0]
    convert div_nonneg (height_log_nonneg (ne_zero_of_irreducible_map hir))
      (show (0 : ℝ) ≤ 8*d by positivity) using 1
    field_simp; ring)
  norm_num [degreeAllowance] at ha
  exact ha

end
end CCDN
