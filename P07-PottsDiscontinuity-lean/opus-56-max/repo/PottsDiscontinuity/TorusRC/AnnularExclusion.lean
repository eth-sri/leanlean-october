module

public import PottsDiscontinuity.TorusRC.CylinderEvents
public import PottsDiscontinuity.TorusRC.DualPathSeparation
public import PottsDiscontinuity.TorusRC.Association
public import PottsDiscontinuity.TorusLoops.FiniteEnergy
public import PottsDiscontinuity.Torus.RibbonConnectivity
public import PottsDiscontinuity.TorusRC.LiftedPaths
public import PottsDiscontinuity.TorusTopology.LiftedEdgeCover
public import PottsDiscontinuity.Torus.RibbonAttachment
public import PottsDiscontinuity.TorusRC.WindingPeriods
public import PottsDiscontinuity.TorusRC.TiltDuality

/-! # A genuine dual vertical winding blocks primal strip crossings -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength TorusTopology SixVertex

variable {N M : ℕ}

/-- Signed passage of the diagonal step from `a` to `b` below `z`, between columns `z.1` and `z.1 + 1`. -/
def passBelow (a b z : ℤ × ℤ) : ℤ :=
  (if a.1 = z.1 ∧ b.1 = z.1 + 1 ∧ b.2 < z.2 then 1 else 0) -
    if b.1 = z.1 ∧ a.1 = z.1 + 1 ∧ a.2 < z.2 then 1 else 0

theorem passBelow_step {a b z w : RotatedVertex} (hab : rotatedLattice.Adj a b) (hzw : rotatedLattice.Adj z w)
    (hx : w.val.1 = z.val.1 + 1)
    (hc : ¬(a.val.1 + b.val.1 = z.val.1 + w.val.1 + 2 ∧ a.val.2 + b.val.2 = z.val.2 + w.val.2)) :
    passBelow a.val b.val w.val - passBelow a.val b.val z.val =
      (if a.val.1 = w.val.1 ∧ a.val.2 < z.val.2 then 1 else 0) -
        if b.val.1 = w.val.1 ∧ b.val.2 < z.val.2 then 1 else 0 := by
  obtain ⟨⟨a, a'⟩, i, ha⟩ := a
  obtain ⟨⟨b, b'⟩, j, hb⟩ := b
  obtain ⟨⟨z, z'⟩, k, hz⟩ := z
  obtain ⟨⟨w, w'⟩, l, hw⟩ := w
  simp only [rotatedLattice, passBelow, abs_eq (zero_le_one' ℤ)] at *
  obtain ⟨h₁ | h₁, h₂⟩ := hab <;> simp (disch := omega) only [hx] <;> grind

theorem darts_telescope {V : Type*} {G : SimpleGraph V} (φ : V → ℤ) (f g : V → V → ℤ) {u v : V} (p : G.Walk u v)
    (h : ∀ d ∈ p.darts, f d.fst d.snd - g d.fst d.snd = φ d.fst - φ d.snd) :
    (p.darts.map fun d => f d.fst d.snd).sum - (p.darts.map fun d => g d.fst d.snd).sum = φ u - φ v := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons] at *
    have := ih h.2
    omega

end PottsDiscontinuity.TorusRC
