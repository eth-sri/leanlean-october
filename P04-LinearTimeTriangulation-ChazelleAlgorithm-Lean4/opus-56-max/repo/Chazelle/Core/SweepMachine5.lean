module

public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine4

/-!
# The sweep (WP-D), part 21: the abstract machine, the acceptance test of a detection shot

The RAM decides whether a hit of a detection shot (in the model of a chain `C`, at the arcs of the
window region `U`) is genuine by the test `Accept` of design §9.3, computed from the arrival
position `(p, t)` of the hit (primitive `arrivalPos`), the turning tests at a walk vertex
(`turnNext`, `turnPrev`), an abscissa test, and at most one more shot (at the arcs of the region
of the arc beginning or ending at the vertex).  `ArcList M F U L`: the list `L` of key pairs is the
list of the arcs of `U` (read from the region record).

* `accept_sound`: an accepted hit is genuine;
* `accept_complete`: a genuine hit whose arrival key lies in an arc of `U` (open, or its end), with
  the lists of the neighbouring regions available, is accepted.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext)
namespace Sweep

section ChainModel

variable {t τ' : ℝ}

variable (C : Chain)

/-- **A chord along a ray leaving a walk position is attached there**: if the ray from the point of
the position `(p, t)` in direction `τ'` starts in the left sector and along an admissible chord,
the chord is attached at `(p, t)`. -/
theorem sideAttach_of_along (hP : C.P.Simple) {e : Set Point} (he : e ∈ C.augChords)
    {p : ℕ} (hp : p < C.model.W.n) (ht : 0 ≤ t) (ht1 : t < 1)
    (hτ' : τ' = 1 ∨ τ' = -1)
    (hsec : sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) τ' 1))
    (hev : ∀ᶠ s in 𝓝[>] 0, rayPt (C.model.W.sidePt p t) τ' s ∈ e) :
    C.model.W.SideAttach e p t := by
  set z := C.model.W.sidePt p t with hz
  have hzD : z ∉ C.dom := (FactsChain.walkAx C hP).trace p hp t ht ht1.le
  have hsec' : ∀ s > 0, sideLeft C.model.W p t (rayPt z τ' s) :=
    fun s hs => (sideLeft_rayPt_iff _ p t τ' one_pos hs).1 hsec
  obtain_y_4
  obtain ⟨s₁, hs₁, hs₁0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hzy : z.2 = y := by simpa [rayPt] using hs₁.1
  have hzpt : ((z.1, y) : Point) = z := Prod.ext rfl hzy.symm
  refine ⟨hp, ht, ht1, ?_, 1, one_pos, fun x hx hxz _ => ?_⟩
  · rcases hτ' with rfl | rfl
    · exact ⟨hzy, by
          by_contra_h
          have := hs.2.1; grind, by
          have := hs₁.2.2; grind⟩
    · exact ⟨hzy, by
          have := hs₁.2.1; grind, by
          by_contra_h_2
          have := hs.2.2; grind⟩
  · obtain ⟨hxy⟩ := hx
    rcases hτ' with rfl | rfl
    · have hzl : z.1 = l := by
        rcases (show l ≤ z.1 by
            by_contra_h
            have := hs.2.1; grind).lt_or_eq with h | h
        · exact absurd (by rw [← hzpt]; exact hH.open_mem _ h (by
                                            have := hs₁.2.2; grind)) hzD
        grind
      have hxl' : l < x.1 := by
        grind
      have e : x = rayPt z 1 (x.1 - l) :=
        by grind
      grind
    · have hzr : z.1 = r := by
        rcases (show z.1 ≤ r by
            by_contra_h_2
            have := hs.2.2; grind).lt_or_eq with h | h
        · exact absurd (by rw [← hzpt]; exact hH.open_mem _ (by
                                            have := hs₁.2.1; grind) h) hzD
        omega
      have e : x = rayPt z (-1) (r - x.1) :=
        by grind
      grind
