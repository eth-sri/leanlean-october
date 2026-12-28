module

public import OAI.NumberTheory.DirichletL.Reflection.TerminalThreshold
public import OAI.NumberTheory.DirichletL.Reflection.RamifiedWidth

public section

namespace OAI.SevenEighths.InverseReflectedPhase

lemma fixed_abs_log_threshold (C η) (hη : 0<η) :
    ∃ Z₀, 1<Z₀ ∧ ∀ Z, Z₀≤Z → |Real.logb Z C|≤η := by
  obtain ⟨Z₀,hZ₀,h⟩ := InverseTerminalWidths.constant_log_error
    (Real.exp |Real.log C|) η (Real.exp_pos _) hη
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ
  have hh := h Z hZ
  simpa only [Real.logb,Real.log_exp,abs_div,abs_of_pos (Real.log_pos (lt_of_lt_of_le hZ₀ hZ))] using hh

lemma reflectedExponent_threshold_error (O₀ H S₀ B₀ za v ell el Td err η)
    (herr : |err|≤η) :
    InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell el (Td+err) ≤
      InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell el Td+η/2 := by
  have hη : 0≤η := by grind
  have he : -η≤err := by grind
  have hh : max 0 (Td-v-3*ell-el) ≤ max 0 (Td+err-v-3*ell-el)+η := by
    grind
  unfold InverseTerminalWidths.reflectedExponent
  linarith
