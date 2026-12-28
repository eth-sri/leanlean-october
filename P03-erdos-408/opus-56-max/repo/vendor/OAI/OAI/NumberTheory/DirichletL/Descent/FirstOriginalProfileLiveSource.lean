module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileParents

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMomentFirstOriginalProfile

open InverseMoment SecondPassArithmetic InverseMomentFirstChildWindows

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

variable (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

section
variable (pool : Finset ι) (Q : Finset (ι→₀ℕ))

def refinedOuter (k)
    (gate)  :=
  (originalOuterCell p pool Q k).filter gate

section
variable (labels : Finset (Ideal O)) (β : Ideal O→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→Ideal O→Finset ι→ℝ) (Y : ℝ) (k : SourceIndex) (gate : FirstOriginalOuter ι→Prop)

def refinedSource  :=
  (sourceCell (originalNorms p)
    (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y) k).filter
      (fun x=>gate x.1 ∧ firstOriginalWeight p β cutoff x.1 x.2≠0)

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
lemma refinedSource_subset :
    refinedSource p pool Q labels β cutoff Y k gate⊆sourceCell (originalNorms p)
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y) k :=
  Finset.filter_subset _ _

end

end

omit [∀ (i : ι), (Ideal.span {p i}).IsMaximal] in
lemma original_weight_frequency (β)
    (cutoff)
    (x : OriginalIndex ι) (hx : firstOriginalWeight p β cutoff x.1 x.2≠0) :
    x.2.2∈reopenedPhysicalCutoff p x.1.1 x.2.1 (cutoff x.1.1 x.1.2.1 x.2.1) x.1.2.2 := by
  by_contra hh
  exact hx (by simp [firstOriginalWeight,hh])

def labelGate (j) (x)  :=
  InverseSecondSourceBlocks.dyadIndex (InverseFirstGlobalCaps.jNorm p x)=j

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
lemma refinedOuter_label (pool) (Q) (k) (j) :
    refinedOuter p pool Q k (labelGate p j)=
      (InverseFirstGlobalCaps.outerCell p pool Q k).filter
        (fun x=>InverseSecondSourceBlocks.dyadIndex (InverseFirstGlobalCaps.jNorm p x)=j) := by
  rw [refinedOuter,originalOuterCell_eq_caps]
  ext x
  simp [labelGate]
