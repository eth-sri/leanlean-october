module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailWeights
public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailKernel

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialHighFrequencyTail

open InverseInitialPhysicalMeasure

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

def sourceKey (x : Point ι) : Fin 5→Finset ι :=
  ![x.common,x.divisor,x.overlap,x.left,x.right]

def sourcePoint (k : Fin 5→Finset ι) (h : O) : Point ι :=
  ⟨k 0,k 1,k 2,k 3,k 4,h⟩

omit [DecidableEq ι] in
theorem sourcePoint_key (x : Point ι) : sourcePoint (sourceKey x) x.frequency=x := by
  cases x
  rfl

variable (S : Finset (Point ι))

def sourceKeys  := S.image sourceKey

section
variable (k : Fin 5→Finset ι)

def sourceFrequencies  :=
  (S.filter (fun x=>sourceKey x=k)).image Point.frequency

theorem mem_sourceFrequencies (h : O) :
    h∈sourceFrequencies S k ↔ sourcePoint k h∈S := by
  constructor
  · intro hh
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hh
    grind [sourcePoint_key]
  · intro hh
    apply Finset.mem_image.mpr
    refine ⟨sourcePoint k h,Finset.mem_filter.mpr ⟨hh,?_⟩,rfl⟩
    funext i
    fin_cases i <;> rfl

end

theorem source_sum_fibers (f : Point ι→ℂ) :
    ∑x∈S,f x = ∑k∈sourceKeys S,∑h∈sourceFrequencies S k,f (sourcePoint k h) := by
  rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=sourceKeys S) (g:=sourceKey)
    (fun x hx=>Finset.mem_image.mpr ⟨x,hx,rfl⟩) f]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sourceFrequencies,Finset.sum_image]
  · apply Finset.sum_congr rfl
    grind [sourcePoint_key]
  · intro x hx y hy hxy
    grind [sourcePoint_key]
