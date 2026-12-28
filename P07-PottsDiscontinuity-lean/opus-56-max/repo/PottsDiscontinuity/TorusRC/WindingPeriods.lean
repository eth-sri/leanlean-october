module

public import Mathlib
public import PottsDiscontinuity.TorusRC.Association
public import PottsDiscontinuity.TorusLoops.FiniteEnergy
public import PottsDiscontinuity.Torus.RibbonConnectivity
public import PottsDiscontinuity.TorusRC.LiftedPaths
public import PottsDiscontinuity.TorusTopology.LiftedEdgeCover
public import PottsDiscontinuity.Torus.RibbonAttachment

/-! # Repeating a genuine lifted vertical period -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength TorusTopology

variable {N M : ℕ}

/-- Any finite lifted walk fits between a pair of integral vertical periods. -/
theorem walk_between_periods (hMp : 0 < M) {G : SimpleGraph RotatedVertex}
    {u v : RotatedVertex} (p : G.Walk u v) :
    ∃ L : ℕ, ∀ z ∈ p.support, -(M:ℤ)*L ≤ z.val.2 ∧ z.val.2 ≤ (M:ℤ)*L := by
  classical
  let S := p.support.toFinset
  let L := ∑ z ∈ S, z.val.2.natAbs
  refine ⟨L,?_⟩
  intro z hz
  have hNat : z.val.2.natAbs ≤ L :=
    Finset.single_le_sum (f := fun z : RotatedVertex => z.val.2.natAbs)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hz)
  have hcast : (z.val.2.natAbs:ℤ) ≤ L := by exact_mod_cast hNat
  have hlo : -z.val.2 ≤ ((-z.val.2).natAbs:ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hlo
  have hhi : z.val.2 ≤ (z.val.2.natAbs:ℤ) := Int.le_natAbs
  have hM : (1:ℤ) ≤ M := by exact_mod_cast hMp
  have hL : (0:ℤ) ≤ L := by positivity
  constructor <;> nlinarith

end PottsDiscontinuity.TorusRC
