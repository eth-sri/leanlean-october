module

public import OAI.NumberTheory.DirichletL.Reflection.FullDyadic
public import OAI.NumberTheory.DirichletL.Reflection.PhysicalIntegral

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss

open scoped Classical

noncomputable section

lemma shell_windows_one (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
    (K P : Ideal Eis) (hK : K≠0) (hP : P≠0)
    (hKr : QK/2≤(Ideal.absNorm K:ℝ) ∧ (Ideal.absNorm K:ℝ)≤QK)
    (hPr : QP/2≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤QP)
    (j k) (n : dualIdealDyad k) (b : dualIdealDyad j) :
    ∏ i : Fin 4, completedShellWindow (kernelLogCoordinates QK QP ((2:ℝ)^k) ((2:ℝ)^j)
      (Ideal.absNorm K:ℝ) (Ideal.absNorm P:ℝ) (Ideal.absNorm n.val:ℝ) (Ideal.absNorm b.val:ℝ) i) =1 := by
  have hnorm (I : Ideal Eis) (hI : I≠0) : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hn := dualIdealDyad_bounds k n.val n.property
  have hb := dualIdealDyad_bounds j b.val b.property
  apply Finset.prod_eq_one
  intro i hi
  fin_cases i <;> dsimp only [kernelLogCoordinates, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · exact completedShellWindow_log _ _ (hnorm K hK) hQK hKr.1 hKr.2
  · exact completedShellWindow_log _ _ (hnorm P hP) hQP hPr.1 hPr.2
  · exact completedShellWindow_log _ _ (hnorm n.val hn.1) (by positivity) hn.2.1 hn.2.2
  · exact completedShellWindow_log _ _ (hnorm b.val hb.1) (by positivity) hb.2.1 hb.2.2
