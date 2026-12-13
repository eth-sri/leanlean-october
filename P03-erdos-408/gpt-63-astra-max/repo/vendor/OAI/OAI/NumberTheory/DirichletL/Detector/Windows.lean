module

public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CompletedGauss

variable (W : ℝ → ℂ) (hW : HasCompactSupport W) (R : ℝ) (hR : 0 < R)
include hW hR

theorem elementWindow_finite_support :
    Function.support (fun m : Eis => W <| elementNorm m / R) |>.Finite := by
  obtain ⟨B, hB, hbound⟩ := compact_window_bound W hW
  obtain ⟨M, hM⟩ := exists_nat_gt <| B * R
  apply ShortDraftLatticeCount.rowNormBall M |>.finite_toSet.subset
  intro m hm
  apply ShortDraftLatticeCount.mem_rowNormBall_of_absNorm_le
  have hnorm := div_le_iff₀ hR |>.mp <| hbound _ hm
  unfold elementNorm at hnorm
  exact_mod_cast hnorm.trans hM.le

theorem idealWindow_finite_support :
    Function.support (fun I : EisIdeal => W <| 𝒩 I / R) |>.Finite := by
  obtain ⟨B, hB, hbound⟩ := compact_window_bound W hW
  obtain ⟨M, hM⟩ := exists_nat_gt <| B * R
  apply Ideal.finite_setOfPred_absNorm_le M |>.subset
  intro I hI
  exact_mod_cast div_le_iff₀ hR |>.mp (hbound _ hI) |>.trans hM.le

end OAI.SevenEighths.ProbePhysical
