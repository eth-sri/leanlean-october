module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileIdentity
public import OAI.NumberTheory.DirichletL.Descent.FirstChildWindowsLive

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMomentFirstOriginalProfile

open InverseMoment InverseMomentFirstChildWindows InverseSecondSourceBlocks

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

variable (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

def originalNorms (x)  :=
  sourceNorms (leftNorm p) (rightNorm p) (commonNorm p) (activeNorm p)
    (fun x=>divisorElement p x.1) (fun x=>x.2.2) x

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ))

def originalOuterCell (k : SourceIndex)  :=
  (firstOriginalOuter pool Q).filter (fun x=>∀i:Fin 5,
    dyadIndex (originalNorms p ⟨x,(1,1)⟩ i.castSucc)=k i.castSucc)

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem original_cell_subset
    (labels) (Y) (k) :
    sourceCell (originalNorms p)
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y) k ⊆
    firstGlobalRetainedSource p (originalOuterCell p pool Q k) (fun _=>labels) (fun x=>x.1) Y := by
  intro x hx
  obtain ⟨hxs,hk⟩ := Finset.mem_filter.mp hx
  obtain ⟨ho,hf⟩ := Finset.mem_sigma.mp hxs
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_filter.mpr ⟨ho,?_⟩,hf⟩
  intro i
  rw [show originalNorms p ⟨x.1,(1,1)⟩ i.castSucc=originalNorms p x i.castSucc by
      unfold originalNorms sourceNorms
      fin_cases i <;> simp [Fin.castSucc,leftNorm,rightNorm,commonNorm,activeNorm]]
  exact congrFun hk i.castSucc

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
lemma original_outer_cell_subset (k) :
    originalOuterCell p pool Q k⊆firstOriginalOuter pool Q := Finset.filter_subset _ _
