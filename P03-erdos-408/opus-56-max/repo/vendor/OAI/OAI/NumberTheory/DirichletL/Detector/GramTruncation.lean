module

public import OAI.NumberTheory.DirichletL.Detector.GramSourceDivisors

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open CompletedGauss RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)

section
variable (σ : RayRing) (F : Finset SupportedIdeal)

def sourceTruncation (E) (W : ℝ→ℂ) (hW : HasCompactSupport W)
    (Y Q : ℝ) (hY : 0<Y) (U) (v)  :=
  (Q/Y^3:ℝ) *∑C∈F,∑k∈E,originalCommonBlock S hS σ C k W hW Y Q hY U v

def sourceCanonicalSum (E : SupportedIdeal→Finset GramFrequency) (W : ℝ→ℂ) (hW : HasCompactSupport W)
    (Y Q : ℝ) (hY : 0<Y) (U) (v)  :=
  (Q/Y^3:ℝ) *∑C∈F,∑D∈sourceDivisorUnion F W hW Y hY,sourceMobiusWeight W hW Y hY C D*
    ∑k∈E C,canonicalLatticeBlock S hS σ C k (primaryGenerator D.val) W U v
      (Ideal.absNorm (Ideal.span {k.val}) /(Y^2/Q /gramIdealNorm C)) (Y/(gramIdealNorm C*gramIdealNorm D))

end

section
variable (E : Finset GramFrequency) (C : SupportedIdeal)

def exceptionalFrequencies  :=
  E.filter (ExceptionalFrequency S hS C)

def nonexceptionalFrequencies  :=
  E.filter (fun k=>¬ExceptionalFrequency S hS C k)

end

lemma sourceCanonicalSum_split (σ)
    (F) (E) (W) (hW : HasCompactSupport W)
    (Y Q) (hY : 0<Y) (U) (v) :
    sourceCanonicalSum S hS σ F (fun _=>E) W hW Y Q hY U v=
      sourceCanonicalSum S hS σ F (exceptionalFrequencies S hS E) W hW Y Q hY U v+
      sourceCanonicalSum S hS σ F (nonexceptionalFrequencies S hS E) W hW Y Q hY U v := by
  unfold sourceCanonicalSum exceptionalFrequencies nonexceptionalFrequencies
  rw [←mul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro C hC
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  rw [←mul_add,Finset.sum_filter_add_sum_filter_not]
