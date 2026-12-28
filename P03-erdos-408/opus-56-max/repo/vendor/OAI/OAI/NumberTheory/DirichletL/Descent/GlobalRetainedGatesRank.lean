module

public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesChildren

public section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates

open InverseMoment InverseFirstPriorityParents InverseInitialArithmetic FirstPassCubeLabels SecondPassArithmetic InverseSecondSourceBlocks

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}

variable (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

theorem supported_row_rank_decrease (hp : ∀i,p i≠0)
    (extra : CubeCoordinates ι→Finset ι) (original : Finset (Source ι Jo))
    (hvalid : ∀x∈original,SourceValid p x) (hextra : ∀x∈original,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists) (pool)
    (cutoff) (b X Z M ell A t V j eta shortCutoff)
    (hZ : 1<Z) (hA : 0≤A) (ht : 0≤t) (heta : 0≤eta) (hbin : 2≤Z^eta)
    (hterminal : shortCutoff≤ell+V) (hsmall : eta≤shortCutoff/16)
    (h1 : ∀y∈original,‖eisEmbedding (primeProduct p y.cube.support y.cube.leftExponent)‖^2≤Z^(ell+eta))
    (h2 : ∀y∈original,‖eisEmbedding (primeProduct p y.cube.support y.cube.rightExponent)‖^2≤Z^(ell+eta))
    (hJ : ∀y∈original,Z^(j-eta)≤‖eisEmbedding (jLabel p y.cube.support
      (fun i=>y.cube.leftExponent i+y.cube.rightExponent i) y.cube.leftBit y.cube.rightBit)‖^2) :
    let source := supportedRetainedSource p extra original negative J lists pool cutoff b X
    ∀d∈keys p source,actualCellRowExponent Z M ell A t V j eta d+3*shortCutoff/2≤M := by
  intro source d hd
  obtain ⟨x,hx⟩ := (mem_keys_iff p source d).mp hd
  have hxs := cell_subset p source d hx
  exact show childM M ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j eta+3*shortCutoff/2≤M by
      have hk := (supported_frequency_ne_zero p extra original negative J lists pool cutoff b X)
      linarith [show 3*shortCutoff/2 ≤ M-childM M ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j eta by
          have hgt := (actual_second_common_center p hp x ((supported_conditions p hp extra original hvalid hextra negative J lists pool cutoff b X).second_divisor x (cell_subset p source d hx)) Z (secondCellExponent Z d 0) (secondCellExponent Z d 1) eta hZ (by simpa [outerNorms] using (actual_cell_norm_centers p hp source hk d x hx Z eta hZ heta hbin 0).2) (by simpa [outerNorms] using (actual_cell_norm_centers p hp source hk d x hx Z eta hZ heta hbin 1).1))
          have hj := (actual_second_label_center p hp x Z ell j eta hZ ((supported_original_property p extra original negative J lists pool cutoff b X (fun q _ _ _=>‖eisEmbedding (primeProduct p q.support q.leftExponent)‖^2≤Z^(ell+eta)) h1) x hxs) ((supported_original_property p extra original negative J lists pool cutoff b X (fun q _ _ _=>‖eisEmbedding (primeProduct p q.support q.rightExponent)‖^2≤Z^(ell+eta)) h2) x hxs) ((supported_original_property p extra original negative J lists pool cutoff b X (fun q _ _ _=>Z^(j-eta)≤‖eisEmbedding (jLabel p q.support (fun i=>q.leftExponent i+q.rightExponent i) q.leftBit q.rightBit)‖^2) hJ) x hxs))
          unfold childM decrease
          linarith]
