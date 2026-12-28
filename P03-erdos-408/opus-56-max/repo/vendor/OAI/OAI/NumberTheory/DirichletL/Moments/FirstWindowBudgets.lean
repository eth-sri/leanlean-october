module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalAnnularCommonBound

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentFirstWindowBudgets

open CenteredMomentSecondWindowBudget

lemma windowBudget_sum {α }(s)(E:α→ℝ)(hE:∀i∈s,0≤E i)
    (J)(t):
    windowBudget J t (∑i∈s,E i)≤∑i∈s,windowBudget J t (E i) :=by
  unfold windowBudget
  rw [←Finset.sum_mul,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha,Finset.sum_insert ha]
          have hadd:Real.sqrt (E a+∑i∈s,E i)≤Real.sqrt (E a)+Real.sqrt (∑i∈s,E i):=by
            apply Real.sqrt_le_iff.mpr
            constructor
            · positivity
            · nlinarith [Real.sq_sqrt (show 0≤E a by grind),Real.sq_sqrt (Finset.sum_nonneg (fun i hi=>hE i (Finset.mem_insert_of_mem hi))),
                mul_nonneg (Real.sqrt_nonneg (E a)) (Real.sqrt_nonneg (∑i∈s,E i))]
          grind) (pow_nonneg (heightEnvelope_pos t).le _))
    (profileMoment_nonneg J)

universe u
