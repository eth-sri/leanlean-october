module

public import OAI.NumberTheory.DirichletL.Moments.OriginalRadialTail
public import OAI.NumberTheory.DirichletL.Moments.NaturalRowSourceFamily

public section

namespace OAI.SevenEighths.CenteredMomentNaturalRadialCutoff

lemma reciprocal_cutoff_bound (Z xi:ℝ) (order:ℕ) (hZ:0<Z) :
    ((1+Z^xi)^order)⁻¹≤Z^(-xi*(order:ℝ)) := by
  apply (inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hZ _) _) (show (Z^xi)^order≤(1+Z^xi)^order from pow_le_pow_left₀ (Real.rpow_nonneg hZ.le _) (by linarith) order)).trans_eq
  rw [show (Z^xi)^order=Z^(xi*order) by rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le],←Real.rpow_neg hZ.le]
  congr 1
  ring
