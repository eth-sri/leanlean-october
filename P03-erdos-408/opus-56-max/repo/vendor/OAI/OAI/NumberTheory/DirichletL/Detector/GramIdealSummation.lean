module

public import OAI.NumberTheory.DirichletL.Foundation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open ActualEisensteinCubic CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local notation "SupportedIdeal" => {I : Ideal O // Supported I}

section
variable (I : SupportedIdeal)

def gramIdealNorm : ℝ := Ideal.absNorm I.val

lemma gramIdealNorm_pos : 0 < gramIdealNorm I := by
  unfold gramIdealNorm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property.1)

end

theorem supportedIdeal_rpow_finite_bound (r : ℝ) (hr : r < -1) :
    ∃ K, 0 < K ∧ ∀ F,
      ∑ I ∈ F, gramIdealNorm I ^ r ≤ K := by
  let K := 1 + ∑' I : SupportedIdeal, gramIdealNorm I ^ r
  have hn : 0 ≤ ∑' I : SupportedIdeal, gramIdealNorm I ^ r :=
    tsum_nonneg (fun I => Real.rpow_nonneg (gramIdealNorm_pos I).le _)
  refine ⟨K, by positivity, ?_⟩
  intro F
  exact ((show Summable (fun I : SupportedIdeal => gramIdealNorm I ^ r) by
      apply ((CubicEisenstein.fullIdealWeight_summable_norm ((-r:ℝ):ℂ)
            (by simp only [Complex.ofReal_re]; linarith)).comp_injective (show Function.Injective (fun I : SupportedIdeal => I.val) from Subtype.val_injective)).congr
      intro I
      rw [Function.comp_apply,CubicEisenstein.fullIdealWeight,ite_eq_right I.property.1, show (Ideal.absNorm I.val:ℂ) = gramIdealNorm I by simp [gramIdealNorm],Complex.norm_cpow_eq_rpow_re_of_pos (gramIdealNorm_pos I)]
      simp).sum_le_tsum F (fun I _ => Real.rpow_nonneg (gramIdealNorm_pos I).le _)).trans
    (by linarith)
