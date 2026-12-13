module

public import RequestProject.DiskHardyExtension
public import RequestProject.LocalConformalH1Equiv
public import RequestProject.LocalConformalTrace
public import RequestProject.LocalConformalCauchyRiemann

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric

variable (D : ConformalChart)

def localConformalHardyH1Extension : L2Z →L[ℂ] NeumannH1 D.Ω :=
  (localConformalH1Pushforward D).comp diskHardyExtension

@[simp] theorem localConformalH1Pullback_hardyExtension (b : L2Z) :
    D.pull (localConformalHardyH1Extension D b) = diskHardyExtension b :=
  localConformalH1Pullback_pushforward D (diskHardyExtension b)

theorem localConformalDiskHalfTrace_hardyExtension_eq_of_nonpositive (b : L2Z)
    (hneg : ∀ n : ℤ, 0 < n → b n = 0) :
    localConformalDiskHalfTrace D.hR D.F D.hFs D.hL (localConformalHardyH1Extension D b) = b := by
  change diskHalfTrace (D.pull (localConformalHardyH1Extension D b)) = _
  rw [localConformalH1Pullback_hardyExtension]
  exact diskHalfTrace_diskHardyExtension_eq_of_nonpositive b hneg

theorem localConformalHardyH1Extension_cauchyRiemann (b : L2Z) :
    h1Gradient D.Ω 0 (localConformalHardyH1Extension D b) =
      Complex.I • h1Gradient D.Ω 1 (localConformalHardyH1Extension D b) := by
  apply (localConformalH1Pullback_antiholomorphic_iff D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC _).mp
  rw [localConformalH1Pullback_hardyExtension]
  exact diskHardyExtension_cauchyRiemann b

end PolyaNeumann

end
