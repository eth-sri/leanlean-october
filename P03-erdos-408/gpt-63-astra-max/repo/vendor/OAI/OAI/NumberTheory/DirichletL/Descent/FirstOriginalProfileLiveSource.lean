module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfilePhysical
public import OAI.NumberTheory.DirichletL.Descent.FirstLiveCaps
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileScales
public import OAI.NumberTheory.DirichletL.Inversion.FirstGlobalCaps

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile

section
open scoped Classical
open InverseMomentFirstChildWindows ActualEisensteinCubic
variable {ι : Type*} [DecidableEq ι] (p : ι→Eis) [MaximalSpans p]

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma originalNorms_eq_caps : originalNorms p=InverseFirstGlobalCaps.originalNorms p := rfl

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma originalOuterCell_eq_caps (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) :
    originalOuterCell p pool Q k=InverseFirstGlobalCaps.outerCell p pool Q k := by
  unfold originalOuterCell InverseFirstGlobalCaps.outerCell InverseFirstGlobalCaps.outerGate
  ext x
  simp only [Finset.mem_filter,originalNorms_eq_caps,InverseFirstGlobalCaps.originalNorms_outer]

end
open scoped Classical
open InverseMoment ActualEisensteinCubic SecondPassArithmetic InverseMomentFirstChildWindows
variable {ι : Type*} [DecidableEq ι]
variable (p : ι→Eis) [MaximalSpans p]

section
variable (pool : Finset ι) (Q : Finset (ι→₀ℕ))

def refinedOuter (k : SourceIndex)
    (gate : FirstOriginalOuter ι→Prop) : Finset <| FirstOriginalOuter ι :=
  originalOuterCell p pool Q k |>.filter gate

variable (labels : EisIdeals) (β : EisIdeal→(ι→₀ℕ)→ℂ)
  (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (Y : ℝ) (k : SourceIndex)
  (gate : FirstOriginalOuter ι→Prop)

def refinedSource : Finset <| OriginalIndex ι :=
  sourceCell (originalNorms p)
    (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y) k |>.filter
      fun x=>gate x.1 ∧ firstOriginalWeight p β cutoff x.1 x.2≠0

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma refinedSource_subset :
    refinedSource p pool Q labels β cutoff Y k gate⊆sourceCell (originalNorms p)
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) k :=
  Finset.filter_subset _ _

end

section
variable (hp : ∀i,p i≠0) (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals)
  (β : EisIdeal→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma original_weight_frequency
    (x : OriginalIndex ι) (hx : firstOriginalWeight p β cutoff x.1 x.2≠0) :
    x.2.2∈reopenedPhysicalCutoff p x.1.1 x.2.1 (cutoff x.1.1 x.1.2.1 x.2.1) x.1.2.2 := by
  by_contra hh
  exact hx <| by simp [firstOriginalWeight,hh]

include hp in
theorem refined_source_radius
    (Ysource Ychild : ℝ) (k : SourceIndex) (gate : FirstOriginalOuter ι→Prop)
    (hn : ∀I∈labels,I≠0)
    (hcut : ∀x∈refinedOuter p pool Q k gate,∀I∈labels,cutoff x.1 x.2.1 I x.2.2≤Ychild) :
    refinedSource p pool Q labels β cutoff Ysource k gate⊆
      firstGlobalRetainedSource p (refinedOuter p pool Q k gate) (fun _=>labels) (·.1) Ychild := by
  intro x hx
  obtain ⟨hxcell,hgate,hweight⟩ := Finset.mem_filter.mp hx
  obtain ⟨ho,hf⟩ := Finset.mem_sigma.mp <| original_cell_subset p pool Q labels Ysource k hxcell
  have hm := mem_firstRetainedSource p labels x.1.1 Ysource x.2 |>.mp hf
  have houter := Finset.mem_filter.mpr ⟨ho,hgate⟩
  have hE := firstPhysicalMultiplier_ne_zero p hp x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
    x.1.1.leftBit x.1.1.rightBit x.2.1 <| hn x.2.1 hm.1
  apply Finset.mem_sigma.mpr
  refine ⟨houter,mem_firstRetainedSource p labels x.1.1 Ychild x.2 |>.mpr ⟨hm.1,?_⟩⟩
  apply Finset.mem_erase.mpr
  refine ⟨Finset.mem_erase.mp hm.2 |>.1,?_⟩
  apply mem_childFrequencyBall _ hE Ychild x.2.2 |>.mpr
  exact mem_childFrequencyBall _ hE _ x.2.2 |>.mp
    (original_weight_frequency p β cutoff x hweight) |>.trans <| hcut x.1 houter x.2.1 hm.1

end

def labelGate (j : ℕ) (x : FirstOriginalOuter ι) : Prop :=
  InverseSecondSourceBlocks.dyadIndex (InverseFirstGlobalCaps.jNorm p x)=j

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma refinedOuter_label (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) (j : ℕ) :
    refinedOuter p pool Q k (labelGate p j)=
      (InverseFirstGlobalCaps.outerCell p pool Q k).filter
        (fun x=>InverseSecondSourceBlocks.dyadIndex (InverseFirstGlobalCaps.jNorm p x)=j) := by
  rw [refinedOuter,originalOuterCell_eq_caps]
  ext x
  simp [labelGate]

end OAI.SevenEighths.InverseMomentFirstOriginalProfile
