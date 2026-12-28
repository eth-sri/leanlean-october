module

public import OAI.NumberTheory.DirichletL.Descent.ActualChildState

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMoment

open FirstPassCubeLabels InverseSecondSourceBlocks

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι] (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

def actualCellLabels {Jo Jn } (source : Finset (MarkedSecondSource ι Jo Jn))
    (d)  :=
  (cell p source d).image (fun x=>(actualSecondChild p 1 1 x).2.1)

theorem actual_cell_labels_bound (hp : ∀i,p i≠0) {Jo Jn : ℕ}
    (source : Finset (MarkedSecondSource ι Jo Jn)) (hk : ∀x∈source,x.second.frequency≠0)
    (d) (Z B j eta : ℝ) (hZ : 1<Z) (hbin : 2≤Z^eta)
    (hC : ∀x∈source,primeProductNorm p x.firstCommon≤Z^(B+eta))
    (hJ : ∀x∈source,‖eisEmbedding (jLabel p x.cube.support
      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)‖^2≤Z^(j+eta)) :
    ∀I∈actualCellLabels p source d,(Ideal.absNorm I:ℝ)≤Z^ actualCellLabelExponent Z B j eta d := by
  intro I hI
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hI
  exact actual_cell_child_label_power p hp source hk d x hx 1 1 Z B j eta hZ hbin
    (hC x (cell_subset p source d hx)) (hJ x (cell_subset p source d hx))
