module

public import OAI.NumberTheory.DirichletL.Reflection.KernelBaseline
public import OAI.NumberTheory.DirichletL.Descent.MarkedPhase

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open LocalReflectionBrackets

open scoped Classical

noncomputable section

lemma norm_bracket_le_card {F } [Field F] [Fintype F]
    (χ : MulChar F ℂ) (j) (x) : ‖bracket χ j x‖≤(Fintype.card F:ℝ) := by
  have hq : (1:ℝ)≤Fintype.card F := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0:F)⟩
  have hr : 1≤rootCard F := by
    unfold rootCard
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hq)
  have hi : (rootCard F)⁻¹≤1 := (inv_le_one₀ rootCard_pos).mpr hr
  by_cases hj4 : j=4
  · subst j
    by_cases hx : x=0
    · subst x
      rw [norm_bracket_four_zero]
      apply (div_le_iff₀ rootCard_pos).mpr
      nlinarith
    · rw [show ‖bracket χ 4 x‖ = (rootCard F)⁻¹ by
        rw [bracket_four_split]
        simp [hx, Complex.norm_real, Real.norm_of_nonneg rootCard_pos.le]]
      exact hi.trans hq
  · by_cases hj0 : j=0
    · subst j
      exact (norm_bracket_zero_le χ x).trans (hi.trans hq)
    · exact (norm_bracket_nonexceptional_le_one χ j hj4 hj0 x).trans hq
