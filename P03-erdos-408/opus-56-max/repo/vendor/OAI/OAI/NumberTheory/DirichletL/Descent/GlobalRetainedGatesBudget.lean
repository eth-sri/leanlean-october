module

public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesCaps
public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesChildren

public section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates

open InverseMoment InverseSecondSourceBlocks

local notation "O" => ActualEisensteinCubic.O

theorem source_cell_mass_gate {ι : Type*} [DecidableEq ι]
    (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
    {Jo Jn : ℕ} (source : Finset (MarkedSecondSource ι Jo Jn))
    (hk : ∀x∈source,x.second.frequency≠0)
    (Z Lcap ell Ractive j t eta eps pi : ℝ) (hZ : 1<Z) (hj : 0≤j) (heps : 0≤eps)
    (hnorm : ∀x∈source,∀i,outerNorms p x i≤Z^Lcap)
    (hbudget : eps*(ell+Ractive/2+t+Lcap+11*eta/2)≤pi) :
    ∀d∈keys p source,eps*(secondCount ell Ractive j t
      (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)≤pi := by
  intro d hd
  have hg := show secondCellExponent Z d 0≤Lcap by
      obtain ⟨x,hx⟩ := (mem_keys_iff p source d).mp hd
      apply (Real.rpow_le_rpow_left_iff hZ).mp
      rw [second_cell_scale_rpow Z d 0 hZ]
      exact (show scales d 0≤outerNorms p x 0 by simpa only [one_mul,scales] using (le_div_iff₀ (dyadScale_pos _)).mp (cell_ratios p hp source hk d x hx 0).1).trans (hnorm x (cell_subset p source d hx) 0)
  have htheta := secondCellExponent_nonneg Z d 1 hZ
  apply le_trans (mul_le_mul_of_nonneg_left (by unfold secondCount; linarith) heps) hbudget
