module

public import OAI.NumberTheory.DirichletL.Descent.SecondPuncture

public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) (hp : ∀ i, p i ≠ 0)
  [∀ i, (Ideal.span {p i}).IsMaximal]

include hp in

omit [∀ (i : ι), (Ideal.span {p i}).IsMaximal] in
theorem second_residual_norm_power_bound (E G) (hE : E ⊆ G)
    (Z g theta eta : ℝ) (hZ : 0 < Z)
    (hg : primeProductNorm p G ≤ Z^(g+eta))
    (hd : Z^(theta-eta) ≤ primeProductNorm p E) :
    primeProductNorm p (G\E) ≤ Z^(g-theta+2*eta) := by
  rw [show primeProductNorm p (G\E) = primeProductNorm p G/primeProductNorm p E by
      rw [show primeProductNorm p G = primeProductNorm p E*primeProductNorm p (G\E) by rw [←primeProductNorm_union p E (G\E) Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hE]]
      field_simp [(primeProductNorm_pos p hp E).ne']]
  calc
    _ ≤ _ := div_le_div₀ (Real.rpow_pos_of_pos hZ _).le hg
      (Real.rpow_pos_of_pos hZ _) hd
    _ = _ := (Real.rpow_sub hZ _ _).symm
    _ = _ := by ring
