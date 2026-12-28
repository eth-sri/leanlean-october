module

public import OAI.NumberTheory.DirichletL.Descent.GlobalParentSource

public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic RayFourExpansion InverseFirstPriorityParents

local notation "O"=>ActualEisensteinCubic.O

variable {ι :Type*} [DecidableEq ι] {Jo:ℕ}

variable (p:ι→O)[∀i,(Ideal.span {p i}).IsMaximal]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem global_original_priority_slice
    (outer)(pool)(selector)
    (houter:∀x∈outer,x.quotientSupport=∅)
    (negative)(Ψ)(m)(ray)(core)
    (H:Source ι Jo→ℂ):
    ∑x∈globalParentSource outer pool selector,
      globalPriorityOuter p hg negative Ψ m ray core
        (fun x=>(‖selector (eraseFirstQuotient x) x.quotientSupport‖:ℂ)) x*H x =
    ∑x∈outer,∑D∈pool.powerset,
      (priorityOuter p hg x.cube negative Ψ m (selector x) ray core D:ℂ)*H (fillFirstQuotient x D) :=by
  rw [sum_globalParentSource outer pool selector houter]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D hD
  by_cases hs:selector x D≠0
  · rw [ite_eq_left hs]
    simp only [globalPriorityOuter,erase_fillFirstQuotient,eraseFirstQuotient_eq _ (houter x hx)]
    dsimp only [fillFirstQuotient,priorityOuter]
    simp only [norm_one,mul_one,Complex.ofReal_mul]
    ring
  · rw [ite_eq_right hs, show priorityOuter p hg x.cube negative Ψ m (selector x) ray core D=0 by simp only [priorityOuter, not_ne_iff.mp hs,norm_zero,mul_zero,zero_mul]]
    simp
