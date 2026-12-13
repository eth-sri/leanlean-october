module

public import OAI.NumberTheory.DirichletL.Descent.ActualChildState

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι] (p : ι→Eis) [MaximalSpans p]

section
variable {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn) (d : BlockIndex)

def actualCellLabels : EisIdeals :=
  cell p source d |>.image fun x=>actualSecondChild p 1 1 x |>.2.1

lemma actual_cell_labels_cover (x : MarkedSecondSource ι Jo Jn) (hx : x∈cell p source d) :
    (actualSecondChild p 1 1 x).2.1∈actualCellLabels p source d :=
  Finset.mem_image.mpr ⟨x,hx,rfl⟩

end

variable (hp : ∀i,p i≠0) {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn)
  (hk : ∀x∈source,x.second.frequency≠0) (d : BlockIndex) (Z B j eta : ℝ) (hZ : 1<Z)
  (hbin : 2≤Z^eta) (hC : ∀x∈source,primeProductNorm p x.firstCommon≤Z^(B+eta))
  (hJ : ∀x∈source,‖eisEmbedding <| jLabel p x.cube.support
    (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2≤Z^(j+eta))
include hp hk hZ hbin hC hJ

theorem actual_cell_labels_bound :
    ∀I∈actualCellLabels p source d,𝒩 I≤Z^actualCellLabelExponent Z B j eta d := by
  intro I hI
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hI
  exact actual_cell_child_label_power p hp source hk d x hx 1 1 Z B j eta hZ hbin
    (hC x <| cell_subset p source d hx) <| hJ x <| cell_subset p source d hx

theorem actual_cell_squarefree_labels :
    ∀I∈actualCellLabels p source d |>.filter Squarefree,
      Squarefree I ∧ I≠0 ∧ 𝒩 I≤Z^actualCellLabelExponent Z B j eta d := by
  intro I hI
  have hi := Finset.mem_filter.mp hI
  exact ⟨hi.2,hi.2.ne_zero,actual_cell_labels_bound p hp source hk d Z B j eta hZ hbin hC hJ I hi.1⟩

end OAI.SevenEighths.InverseMoment
