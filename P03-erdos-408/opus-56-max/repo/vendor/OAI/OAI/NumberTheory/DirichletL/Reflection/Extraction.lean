module

public import OAI.NumberTheory.DirichletL.Reflection.SourceSum
public import OAI.NumberTheory.DirichletL.Descent.Quotients

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss InverseMoment

open scoped Classical

noncomputable section

variable {φ : Type*} [Fintype φ]

variable (F : PrimeFamily φ) (hF : Pairwise (Function.onFun IsCoprime F.ideal)) (jF : φ → ℕ) (e : φ → Fin 3) (A : Ideal Eis → Ideal Eis → ℂ)
include hF

section
variable (n b : Ideal Eis) (hn : primaryGenerator n ≠ 0) (hb : primaryGenerator b ≠ 0)
include hn hb

lemma frozenBranchColumn_divisibility
    (hz : frozenBranchColumn F jF e A n b ≠ 0) :
    frozenExtracted F jF e 1 ∣ n ∧ frozenExtracted F jF e 2 ∣ b ∧
      ∀ i, jF i=4 → e i=2 → primaryGenerator n ∉ F.ideal i := by
  have hcp : Pairwise (fun i k => IsCoprime (Ideal.span {F.generator i}) (Ideal.span {F.generator k})) := by
    simpa only [PrimeFamily.generator_span] using hF
  simpa only [frozenExtracted,(primaryGenerator_spec n hn).1,(primaryGenerator_spec b hb).1,
    PrimeFamily.generator_span] using reflectedBranch_divisibility (fun i => Ideal.span {F.generator i}) F.generator_good hcp
          jF e (primaryGenerator n) (primaryGenerator b) (mul_ne_zero_iff.mp hz).2

lemma frozenBranchColumn_zero_of_not_dvd
    (hz : ¬ frozenExtracted F jF e 1 ∣ n ∨ ¬ frozenExtracted F jF e 2 ∣ b) :
    frozenBranchColumn F jF e A n b = 0 := by
  grind [frozenBranchColumn_divisibility]

end

theorem frozenBranchColumn_dual_reindex (W : Ideal Eis → Ideal Eis → ℂ) (nset bset : Finset (Ideal Eis))
    (hn : ∀ n ∈ nset, primaryGenerator n ≠ 0) (hb : ∀ b ∈ bset, primaryGenerator b ≠ 0) :
    ∑ n ∈ nset, ∑ b ∈ bset, frozenBranchColumn F jF e A n b*W n b =
      ∑ n ∈ quotientSupport (frozenExtracted F jF e 1) nset,
        ∑ b ∈ quotientSupport (frozenExtracted F jF e 2) bset,
          frozenBranchColumn F jF e A (frozenExtracted F jF e 1 *n) (frozenExtracted F jF e 2 *b)*
            W (frozenExtracted F jF e 1 *n) (frozenExtracted F jF e 2 *b) := by
  classical
  rw [show ∑ n ∈ nset, ∑ b ∈ bset, frozenBranchColumn F jF e A n b*W n b = ∑ n ∈ nset with frozenExtracted F jF e 1 ∣ n, ∑ b ∈ bset with frozenExtracted F jF e 2 ∣ b, frozenBranchColumn F jF e A n b*W n b by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn'
      by_cases hd1 : frozenExtracted F jF e 1 ∣ n
      · rw [ite_eq_left hd1]
        apply Finset.sum_congr rfl
        grind [frozenBranchColumn_zero_of_not_dvd]
      · rw [ite_eq_right hd1]
        apply Finset.sum_eq_zero
        grind [frozenBranchColumn_zero_of_not_dvd],sum_quotientSupport]
  apply Finset.sum_congr rfl
  intro n hn'
  exact sum_quotientSupport _ _ _
