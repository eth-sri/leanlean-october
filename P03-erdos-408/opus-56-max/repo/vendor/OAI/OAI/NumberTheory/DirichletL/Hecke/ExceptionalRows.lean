module

public import OAI.NumberTheory.DirichletL.Hecke.RowClosure

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeExceptionalRows

open HeckeFamily UniqueFactorizationMonoid

variable (S : Finset (Ideal O))

def rows  :=
  {u | u ≠ 0 ∧ ∀ P ∈ normalizedFactors (Ideal.span {u}),
    P ∈ S ∧ (normalizedFactors (Ideal.span {u})).count P < 6}

def bound  := ((∏ P ∈ S, P)^5).absNorm

theorem row_norm_bound (hS : ∀ P ∈ S, Prime P)
    {u } (hu : u ∈ rows S) : (Ideal.span {u}).absNorm ≤ bound S := by
  apply Nat.le_of_dvd _ (map_dvd Ideal.absNorm (by
      have hd := Multiset.prod_dvd_prod_of_le (show normalizedFactors (Ideal.span {u}) ≤ 5 • S.val by
          apply Multiset.le_iff_count.mpr
          intro P
          by_cases hP : P ∈ normalizedFactors (Ideal.span {u})
          · have hp := hu.2 P hP
            have hc : S.val.count P = 1 := Multiset.count_eq_one_of_mem S.nodup hp.1
            rw [Multiset.count_nsmul, hc]
            omega
          · simp only [Multiset.count_eq_zero.mpr hP]
            exact Nat.zero_le _)
      rw [Ideal.prod_normalizedFactors_eq_self (Ideal.span_singleton_eq_bot.not.mpr hu.1), Multiset.prod_nsmul] at hd
      simpa  using hd))
  apply Nat.pos_of_ne_zero
  rw [ne_eq, Ideal.absNorm_eq_zero_iff]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun P hP => (hS P hP).ne_zero))
