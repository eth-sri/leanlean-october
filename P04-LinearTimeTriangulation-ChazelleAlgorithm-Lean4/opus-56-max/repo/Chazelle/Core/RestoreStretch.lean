module

public import Chazelle.Auto
public import Chazelle.Core.RestoreNodeMath

/-!
# WP-E, the search: a stretch of a kind-1 piece

`Stretch M Cα g g' L`: the walk of the host model `M` from vertex `g` agrees, for `L` edges, with
the walk of the chain model of `Cα` from vertex `g'`, inside the double boundary of `Cα`'s walk
(`6 ≤ g'`, `g' + L ≤ 2 m + 6`).  The points of the stretch lie on `Cα`.

`Stretch.arrive` (M2' in offsets): a ray of `M` from the point of a chain end, towards the other
end `B` of an admissible chord of `Cα`'s model, that stays in `M`'s domain and arrives at a
position strictly inside the stretch, arrives at the position of `B` (same offset).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)

variable {d pB : ℕ} {t σ s s' tB L₀ T : ℝ} {a : Point}

/-- **A stretch of a kind-1 piece.** -/
structure Stretch (M : Model) (Cα : Chain) (g g' L : ℕ) : Prop where
  hA : WalkEmbed.Agree M.W Cα.model.W g g' L
  hg : g < M.W.n
  hL0 : 0 < L
  hLn : L < M.W.n
  h6 : 6 ≤ g'
  hgL : g' + L ≤ 2 * Cα.m + 6

namespace Stretch

variable {M : Model} {Cα : Chain} {g g' L : ℕ}

theorem nα (Cα : Chain) : Cα.model.W.n = 2 * Cα.m + 7 := Cα.sideWalk_n _

section
variable (hS : Stretch M Cα g g' L)
include hS

theorem mod' (hd : d ≤ L) :
    (g' + d) % Cα.model.W.n = g' + d :=
  Nat.mod_eq_of_lt (by rw [nα]; have := hS.hgL; omega)

/-- The points of `Cα`'s walk inside the stretch lie on `Cα`. -/
theorem memα (hd : d < L) (ht0 : 0 ≤ t)
    (ht1 : t < 1) : Cα.model.W.sidePt (g' + d) t ∈ Cα.set := by
  have h := Cα.sideWalk_tour_pt_mem Cα.sideBeta (i := g' + d - 6)
    (by have := hS.hgL; omega) (fun h => by exfalso; have := hS.hgL; have := hS.h6; omega) ht0 ht1
  rw [show g' + d - 6 + 6 = g' + d by have := hS.h6; omega] at h
  exact h

/-- The points of `M`'s walk inside the stretch lie on `Cα`. -/
theorem memM (hd : d < L) (ht0 : 0 ≤ t)
    (ht1 : t < 1) : M.W.sidePt ((g + d) % M.W.n) t ∈ Cα.set := by
  rw [hS.hA.sidePt_eq hd, hS.mod' hd.le]
  exact auto hS.memα

end

theorem rayPt_inj (hσ : σ = 1 ∨ σ = -1)
    (h : rayPt a σ s = rayPt a σ s') : s = s' := by
  grind

/-- **Arrival at the other end (M2' in offsets).** -/
theorem arrive (hS : Stretch M Cα g g' L) (hGα : WalkAx Cα.model) {c : Set Point}
    (hc : c ∈ Cα.model.Adm) (hB : Cα.model.W.SideAttach c pB tB)
 (haC : a ∈ Cα.set) (hσ : σ = 1 ∨ σ = -1) (hL₀ : 0 < L₀)
    (hceq : c = Chazelle.segment a (rayPt a σ L₀))
    (hoB : rayPt a σ L₀ = Cα.model.W.sidePt pB tB)
    (hkopen : ∀ s ∈ Ioo 0 1, lerp a (rayPt a σ L₀) s ∈ Cα.dom)
    (hsetD : ∀ x ∈ Cα.set, x ∉ M.D) (hT : 0 < T)
    (hdom : ∀ s, 0 < s → s < T → rayPt a σ s ∈ M.D) (hd : d < L)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hdt : t = 0 → 1 ≤ d)
    (hfar : M.W.sidePt ((g + d) % M.W.n) t = rayPt a σ T)
    (hFA : M.W.SideAttach (chordOf a σ T) ((g + d) % M.W.n) t) :
    pB = g' + d ∧ tB = t := by
  set o := rayPt a σ L₀ with ho
  have harr := auto arrive_other hsetD _ haC hkopen (by rw [hoB]; exact hGα.trace _ hB.1 _ hB.2.1 hB.2.2.1.le) hσ _ hT hdom (by grind [memM])
  have hTL := rayPt_inj hσ harr
  subst hTL
  rw [show chordOf a σ T = c by rw [chordOf_eq_segment hσ hT, hceq]] at hFA
  have hAα := (hS.hA.sideAttach_iff (by have := hS.hg; omega) (by grind [nα]) hd hdt c).1 hFA
  rw [hS.mod' hd.le] at hAα
  obtain ⟨h1⟩ := attach_unique hGα hc hAα hB (by rw [← hS.mod' hd.le, ← hS.hA.sidePt_eq hd, hfar, harr, hoB])
  grind
