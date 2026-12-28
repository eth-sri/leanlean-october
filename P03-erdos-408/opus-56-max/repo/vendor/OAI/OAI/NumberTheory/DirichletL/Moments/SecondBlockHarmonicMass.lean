module

public import OAI.NumberTheory.DirichletL.Moments.SecondBlockCount
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondBlockHarmonicMass

open CenteredMomentCanonicalFirst CenteredMomentSecondRetainedAggregate CenteredMomentSecondBlockAggregate CenteredMomentSecondBlockCount CenteredMomentSecondActiveCount CenteredMomentActiveSource CenteredMomentCommonHarmonicMass

local notation "O" => ActualEisensteinCubic.O

abbrev ActiveSubsets (S) (β) :=
  (p : ActiveLabel S β) × Finset (CommonIndex p.val.1 p.val.2)

abbrev ActiveBlocks (S) (β) (K R H) :=
  (q : ActiveSubsets S β) × SourceBlocks q.1.val.1 q.1.val.2 q.2 K R H

section
variable (C D : Ideal O)

def pairWeight  := 1/Real.sqrt (C.absNorm *D.absNorm)

lemma pairWeight_nonneg : 0≤pairWeight C D := by
  unfold pairWeight
  positivity

end

variable (S : Finset (Ideal O)) (β : Ideal O→ℂ)

def activeSubsetLabel
    (q : ActiveSubsets S β) : Label := (q.1.val,q.2.image Subtype.val)

lemma activeSubsetLabel_injective :
    Function.Injective (activeSubsetLabel S β) := by
  rintro ⟨p,U⟩ ⟨q,V⟩ he
  cases Subtype.ext (congrArg (fun x=>x.1) he)
  cases Finset.image_injective Subtype.val_injective
        (congrArg (fun x=>x.2) he)
  rfl

lemma activeSubsetLabel_mem (Y : ℝ)
    (hN : ∀I∈S,β I≠0 → (I.absNorm:ℝ)≤Y) (q) :
    activeSubsetLabel S β q∈partitionLabels S β Y := (mem_partitionLabels S β Y _).mpr
    ⟨by
        have hs := commonLabels_supported (activeSource S β) _ _ q.1.property
        exact Finset.mem_filter.mpr ⟨q.1.property,
          (commonRadical_norm_le _ _ hs.1.1 hs.2.1).trans ((min_le_left _ _).trans (commonLabel_norm_bounds S β Y hN _ _ q.1.property).1)⟩,commonSubset_support _ _ q.2⟩

lemma active_blocks_sum_eq (K R H) :
    ∑q : ActiveBlocks S β K R H,pairWeight q.1.1.val.1 q.1.1.val.2 =
      ∑p : ActiveLabel S β,∑U : Finset (CommonIndex p.val.1 p.val.2),
        Fintype.card (SourceBlocks p.val.1 p.val.2 U K R H) *pairWeight p.val.1 p.val.2 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact Fintype.sum_sigma _
