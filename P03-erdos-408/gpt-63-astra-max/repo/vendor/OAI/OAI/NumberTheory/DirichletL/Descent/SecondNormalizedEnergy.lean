module

public import OAI.NumberTheory.DirichletL.Descent.SecondModeCanonical
public import OAI.NumberTheory.DirichletL.Descent.SecondPhysicalRows
public import OAI.NumberTheory.DirichletL.Inversion.InitialClippedColumns

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open InverseSecondFibers SecondPassArithmetic CompletedGauss JointLogSeparation
open IdealMobiusDivisorSum InverseInitialClippedColumns

lemma child_ball_neg (R : ℝ) (k : Eis) :
    -k ∈ nonzeroChildFrequencyBall 1 R ↔ k ∈ nonzeroChildFrequencyBall 1 R := by
  simp only [mem_nonzeroChildFrequencyBall _ one_ne_zero,one_mul,map_neg,norm_neg]

lemma child_ball_sum_neg {β : Type*} [AddCommMonoid β] (R : ℝ) (F : Eis → β) :
    ∑ k ∈ nonzeroChildFrequencyBall 1 R,F (-k) =
      ∑ k ∈ nonzeroChildFrequencyBall 1 R,F k := by
  apply Finset.sum_bij fun k _ => -k
  · intro k hk
    exact child_ball_neg R k |>.mpr hk
  · simp
  · intro b hb
    exact ⟨-b,child_ball_neg R b |>.mpr hb,neg_neg b⟩
  simp

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

section
variable (K : ℕ)

def secondLabelWeight (f : EisIdeal) : ℝ := (idealDivisors f |>.card : ℝ)^(9+4*K)

variable (labels : EisIdeals) (rows : Finset Eis) (R : ℝ) (γ : OuterTriple)
  (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots : Finset σ)
  (lists : σ → Finset ι) (a : σ → ι → ℂ) (ω : ℝ → ℂ) (Z N V : ℝ) (hZ : 0 < Z)
  (t : Frequency × (Fin 6 → ℝ))
include hZ

theorem second_left_normalized_energy :
    secondLabelEnergy K labels rows (secondModeLeft p hp hcop hg pool Ψ m z slots lists a ω (Z^N) t) γ =
      Z^(max 0 N+V) * normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ z)
        (actualSecondInheritedPuncture m γ) slots lists a labels rows (secondLabelWeight K)
        (clippedTest ω (Z^(max 0 N-N)) <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2 4)
        (Z^max 0 N) Z (max 0 N+V) := initial_columnEnergy_clipping_normalized p hp hcop hg pool (secondRayMinus Ψ z)
    (actualSecondInheritedPuncture m γ) slots lists a labels rows (secondLabelWeight K) ω hZ N V _

theorem second_right_normalized_energy :
    secondLabelEnergy K labels (nonzeroChildFrequencyBall 1 R)
      (secondModeRight p hp hcop hg pool Ψ m z slots lists a ω (Z^N) t) γ =
      Z^(max 0 N+V) * normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ z)
        (actualSecondInheritedPuncture m γ) slots lists a labels (nonzeroChildFrequencyBall 1 R) (secondLabelWeight K)
        (clippedTest ω (Z^(max 0 N-N)) <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2 5)
        (Z^max 0 N) Z (max 0 N+V) := by
  have he : secondLabelEnergy K labels (nonzeroChildFrequencyBall 1 R)
      (secondModeRight p hp hcop hg pool Ψ m z slots lists a ω (Z^N) t) γ =
      columnEnergy p hp hcop hg pool (secondRayPlus Ψ z) (actualSecondInheritedPuncture m γ)
        slots lists a labels (nonzeroChildFrequencyBall 1 R) (secondLabelWeight K)
        (childLogTest ω <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2 5) (Z^N) := by
    unfold secondLabelEnergy columnEnergy
    apply Finset.sum_congr rfl
    intro f hf
    simp only [secondLabelWeight,secondModeRight,secondCanonicalPolynomial]
    apply congrArg ((idealDivisors f |>.card : ℝ)^(9+4*K)*·)
    exact child_ball_sum_neg (β:=ℝ) R fun k => ‖finiteCanonicalMarkedRow p hp hcop hg pool
      (secondRayPlus Ψ z) (actualSecondInheritedPuncture m γ) (primaryGenerator f) k
      slots lists a (childLogTest ω <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2 5) <| Z^N‖^2
  rw [he]
  apply initial_columnEnergy_clipping_normalized <;> assumption

end

omit [DecidableEq σ] in
theorem normalized_child_energy_radical_puncture
    (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (labels : EisIdeals) (rows : Finset Eis) (D : EisIdeal → ℝ)
    (W : ℝ → ℂ) (X Z F : ℝ) :
    normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D W X Z F =
    normalizedColumnEnergy p hp hcop hg pool Ψ
      (ConcretePrimeRowBridge.idealGenerator ⟮m⟯.radical)
      slots lists a labels rows D W X Z F := by
  unfold normalizedColumnEnergy
  apply Finset.sum_congr rfl
  intro f hf
  apply congrArg (D f*·)
  apply Finset.sum_congr rfl
  intro k hk
  rw [finiteCanonicalMarkedRow_radical_puncture p hp hcop hg pool Ψ m (primaryGenerator f) k slots lists a W X]

end OAI.SevenEighths.InverseMoment
