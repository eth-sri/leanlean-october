module

public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesGeometry

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates

open InverseMoment InverseFirstPriorityParents InverseWholePriorityRetainedSource InverseInitialArithmetic InverseSecondUniformCutoff SecondPassArithmetic InverseSecondSourceBlocks

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}

variable (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

section
variable (extra : CubeCoordinates ι→Finset ι) (original : Finset (Source ι Jo)) (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι) (cutoff : Finset ι→Finset ι→ℝ) (b X : ℝ)

def supportedRetainedSource  :=
  geometrySource p (retainedSource p extra original negative J lists pool cutoff) b X

lemma supported_subset :
    supportedRetainedSource p extra original negative J lists pool cutoff b X⊆
      retainedSource p extra original negative J lists pool cutoff := geometrySource_subset p _ b X

end

lemma supported_conditions (hp : ∀i,p i≠0)
    (extra : CubeCoordinates ι→Finset ι) (original : Finset (Source ι Jo))
    (hvalid : ∀x∈original,SourceValid p x) (hextra : ∀x∈original,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists) (pool)
    (cutoff) (b X) :
    ActualSecondSourceConditions p (supportedRetainedSource p extra original negative J lists pool cutoff b X) :=
  ActualSecondSourceConditions.mono p (unified_conditions p hp extra original hvalid hextra negative J lists pool (fun _=>cutoff))
    (supported_subset p extra original negative J lists pool cutoff b X)

lemma supported_frequency_ne_zero
    (extra : CubeCoordinates ι→Finset ι) (original : Finset (Source ι Jo))
    (negative : Bool) (J : Finset σ) (lists) (pool)
    (cutoff) (b X) :
    ∀x∈supportedRetainedSource p extra original negative J lists pool cutoff b X,x.second.frequency≠0 := by
  intro x hx
  exact unified_frequency_ne_zero p pool _ (fun _=>cutoff) x
    (supported_subset p extra original negative J lists pool cutoff b X hx)

theorem supported_cell_row_gates (hp : ∀i,p i≠0)
    (extra : CubeCoordinates ι→Finset ι) (original : Finset (Source ι Jo))
    (negative : Bool) (J : Finset σ) (lists) (pool)
    (Z M r ell V delta A B j t eta tau L b X)
    (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta) (hL0 : 0≤L)
    (hL : L≤Z^(r-A-B-t+4*eta)) :
    let source := supportedRetainedSource p extra original negative J lists pool
      (fun G E=>uniformSecondRadius p Z delta eta G E L
        (Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau)) (Z^tau)) b X
    (∀x∈source,x.second.frequency∈nonzeroChildFrequencyBall (actualSecondMultiplier p x)
      (actualCellRowRadius Z M ell A t V j eta (index p x))) ∧
    ∀d∈keys p source,0≤actualCellRowExponent Z M ell A t V j eta d := by
  intro source
  have hgates := actual_cell_uniform_source_gates p hp source Z M r ell V delta A B j t eta tau L
    hZ heta hbin hL0 hL (by
        intro x hx
        exact ((mem_unifiedSource p pool _ _ x).mp
          (supported_subset p extra original negative J lists pool _ b X hx)).2.2.2.2)
  refine ⟨?_,by
      intro d hd
      obtain ⟨x,hx⟩ := (mem_keys_iff p source d).mp hd
      have hr := actual_second_row_radius_one p (cell p source d)
        (actualCellRowRadius Z M ell A t V j eta d) ⟨x,hx⟩ (hgates d)
      exact (Real.rpow_le_rpow_left_iff hZ).mp (by simpa only [Real.rpow_zero,actualCellRowRadius] using hr)⟩
  intro x hx
  exact hgates _ x (Finset.mem_filter.mpr ⟨hx,rfl⟩)
