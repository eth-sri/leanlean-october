module

public import OAI.NumberTheory.DirichletL.Descent.SecondModeEnergy
public import OAI.NumberTheory.DirichletL.Inversion.InitialClippedColumns

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic CompletedGauss IdealMobiusDivisorSum InverseInitialClippedColumns

noncomputable section

lemma child_ball_neg (R) (k) :
    -k ∈ nonzeroChildFrequencyBall 1 R ↔ k ∈ nonzeroChildFrequencyBall 1 R := by
  simp only [mem_nonzeroChildFrequencyBall _ one_ne_zero,one_mul,map_neg,norm_neg]

lemma child_ball_sum_neg {β } [AddCommMonoid β] (R) (F : Eis → β) :
    ∑ k ∈ nonzeroChildFrequencyBall 1 R,F (-k) =
      ∑ k ∈ nonzeroChildFrequencyBall 1 R,F k := by
  apply Finset.sum_bij (fun k _ => -k)
  · intro k hk
    exact (child_ball_neg R k).mpr hk
  · simp
  · intro b hb
    exact ⟨-b,(child_ball_neg R b).mpr hb,neg_neg b⟩
  simp

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

def secondLabelWeight (K) (f : Ideal Eis)  := ((idealDivisors f).card : ℝ)^(9+4*K)

omit [DecidableEq σ] in
theorem normalized_child_energy_radical_puncture
    (pool : Finset ι) (Ψ) (m)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (labels) (rows) (D)
    (W) (X Z F : ℝ) :
    normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D W X Z F =
    normalizedColumnEnergy p hp hcop hg pool Ψ
      (ConcretePrimeRowBridge.idealGenerator (Ideal.span {m}).radical)
      slots lists a labels rows D W X Z F := by
  unfold normalizedColumnEnergy
  apply Finset.sum_congr rfl
  intro f hf
  apply congrArg (fun x => D f*x)
  apply Finset.sum_congr rfl
  intro k hk
  rw [show finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator f) k slots lists a W X = finiteCanonicalMarkedRow p hp hcop hg pool Ψ (ConcretePrimeRowBridge.idealGenerator (Ideal.span {m}).radical) (primaryGenerator f) k slots lists a W X by
      simp only [finiteCanonicalMarkedRow,fixedChildRow,secondChildColumn,
        ←rowCoprimeMask_radical_generator p]]
