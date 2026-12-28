module

public import OAI.NumberTheory.DirichletL.Reflection.ActualSelected

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss

noncomputable section

variable (J F Q Q₀ : Ideal Eis) (A : Finset (FreeReflection.pool J Q Q₀))

def frozenInactiveWeight  :=
  ∏ b∈ Finset.univ \A,
    if completedLocalExponent J F b.val=0 then 1-(Ideal.absNorm b.val:ℂ)⁻¹ else 0

lemma frozenInactiveWeight_norm :
    ‖frozenInactiveWeight J F Q Q₀ A‖≤1 := by
  unfold frozenInactiveWeight
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · simp
  · intro b hb
    split_ifs
    · have hi : (Ideal.absNorm b.val:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne ((poolPrimeFamily J Q Q₀).ideal b))))
      rw [show 1-(Ideal.absNorm b.val:ℂ)⁻¹ =(1-(Ideal.absNorm b.val:ℝ)⁻¹ :ℝ) by
          push_cast
          rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      simp
    · simp
