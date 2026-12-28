module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvFace
public import Chazelle.Core.ShootCutBox

/-!
# The sweep (WP-D), stage 2: the regions faced at a position of the walk of `C₂` (task F, math)

For a proper position `x = (e, h)` of a chain model (key `e + t`, `t` the parameter) that is a
walk vertex or not a cut, and the spine answer `j` of double identification (`locJ`):

* `frc_after`, `frc_before`: a non-cut position faces the region of the arc at `j` just after
  and just before it (any parameter);
* `frc_box_noncut`: a walk vertex on the box (`e < 6`) is never a cut (box corners and the top of
  the slit are outside the height band of the chords);
* at a walk vertex of the tour, `face_after_eq` … `face_before_ne` (`SweepEvFace`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

namespace Sweep

section FaceR

variable {j e : ℕ} {t : ℝ}

variable {M : Model} {Q : Polygon} {N : NF}

section
variable (hN : M.IsNF Q N) (hj : j < N.arcs.length) (he : e < M.W.n) (ht0 : 0 ≤ t)
include hN hj he ht0

/-- **A non-cut position faces the region of the arc at `j` just after it.** -/
theorem frc_after
    (hl1 : N.F M Q = ∅ ∨ sideInArc (sk M Q N j) (ek M Q N j) (e + t)) :
    AfterFaces M e t (regOf M Q N (N.arc (sj N j)).reg) := by
  obtain ⟨-, harc⟩ := arc_regOf hN hj
  rcases hl1 with hF | hin
  · exact ⟨1, one_pos, fun s hs0 _ hs2 => faces_of_empty harc hF he (by linarith) hs2⟩
  · obtain_δ
    refine ⟨δ, hδ, fun s hs0 hs1 hs2 => ?_⟩
    refine harc.2.2.2.2.2.2 e (t + s) he (by linarith) hs2 ?_
    grind

/-- **A non-cut position faces the region of the arc at `j` just before it.** -/
theorem frc_before
    (ht1 : t < 1)
    (hl1 : N.F M Q = ∅ ∨ sideInArc (sk M Q N j) (ek M Q N j) (e + t)) :
    BeforeFaces M e t (regOf M Q N (N.arc (sj N j)).reg) := by
  obtain ⟨-, harc⟩ := arc_regOf hN hj
  rcases ht0.lt_or_eq with htp | rfl
  · rcases hl1 with hF | hin
    · refine ⟨1, one_pos, fun _ s hs0 _ hst => ?_, by grind⟩
      exact faces_of_empty harc hF he (by linarith) (by linarith)
    · obtain_δ
      refine ⟨δ, hδ, fun _ s hs0 hs1 hst => ?_, by grind⟩
      refine harc.2.2.2.2.2.2 e (t - s) he (by linarith) (by linarith) ?_
      grind
  · rcases hl1 with hF | hin
    · exact auto beforeFaces_of_empty
    · rw [add_zero] at hin
      exact auto beforeFaces_of_inArc

end

end FaceR

section Box

variable {C : Chain} {P : Polygon} {N : NF}

/-- **A walk vertex on the box is not a cut.** -/
theorem frc_box_noncut (hP : C.P.Simple) (hN : C.model.IsNF P.sheared N) {e : ℕ}
    (he : e < 6) : ¬ C.model.IsCut (N.F C.model P.sheared) e := by
  intro hc
  obtain ⟨U, hU, b, hab⟩ := (arcCover _ _ _ (auto Or.inl) hN.1).2 _ hc
  obtain ⟨i, hi, his, -⟩ := auto NFLoc.listed_of_isArc
  obtain ⟨hs, -⟩ := Restore.arc_abs_lt hP hN (by
      obtain ⟨c, hc', -⟩ := hc; exact ⟨c, hc'⟩) hi
  obtain ⟨pps, -⟩ := (regOf_spec hN).2.2.2.2.2.2 _ hi
  obtain ⟨hedge, -⟩ := (key_eq_nat_iff pps e).1 his
  have hpar : C.model.param P.sheared (N.arc i).s = 0 := by
    grind [Model.key]
  have hv : C.model.pos P.sheared (N.arc i).s = C.model.W.vtx e := by
    show C.model.W.sidePt (N.arc i).s.edge (C.model.param P.sheared (N.arc i).s) = _
    grind [Polygon.sidePt]
  rcases auto ShootCut.walk_vtx_box (C := C) (q := e) with h | h <;> grind
  all_goals grind
