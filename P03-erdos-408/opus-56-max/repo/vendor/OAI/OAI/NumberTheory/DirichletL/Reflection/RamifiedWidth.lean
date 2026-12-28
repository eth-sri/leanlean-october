module

public import OAI.NumberTheory.DirichletL.Reflection.KernelActual
public import OAI.NumberTheory.DirichletL.Inversion.TerminalWidths

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedDyadic CompletedGauss

noncomputable section

section
variable (Z : ℝ) (m : ℕ)

lemma literal_ramified_log_width :
    3*Real.logb Z (ramifiedScale 1 completedRamifiedStep m) =
      m *Real.logb Z 3 := by
  rw [ramifiedScale,one_mul,Real.logb_pow,completedRamifiedStep,
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
  ring

lemma literal_ramified_width_offset :
    3*Real.logb Z (ramifiedScale 1 completedRamifiedStep m) =
      InverseTerminalWidths.ramifiedWidth Z m + 4*Real.logb Z 3 := by
  rw [literal_ramified_log_width]
  unfold InverseTerminalWidths.ramifiedWidth
  ring

end

lemma reflectedExponent_ramified_shift (O₀ H S₀ B₀ za v ell el Td δ) :
    InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell el Td =
      InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell (el-δ) (Td-δ)-2*δ/3 := by
  unfold InverseTerminalWidths.reflectedExponent
  grind
