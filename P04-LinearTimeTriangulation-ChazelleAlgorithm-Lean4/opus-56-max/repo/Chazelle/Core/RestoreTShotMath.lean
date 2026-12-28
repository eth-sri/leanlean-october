module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreShoot
public import Chazelle.Core.RestoreHoles
public import Chazelle.Core.RestoreTNear
public import Chazelle.Core.ShotListTop

/-!
# WP-E, the candidate test: the shot is the first exit

The shot of the candidate test returns the first hit of the ray on a set `A` between the arc
points outside the holes (`loSet`) and all arc points (`hiSet`).  When the ray starts in the
region `U` and the arc array lists every arc of `U`:

* `exit_lo`: the ray leaves the domain first at a point of `loSet` (local shooting, and the
  holes are near the origin, so they never contain the exit point: `no_common_edge`);
* `firstHit_exit`: the first hit on `A` is that exit;
* `not_noHit`: if the ray leaves the domain at all, the shot hits.
* `arrival_of_attach`: a position at which the chord is attached at its far end is an arrival
  position of the ray; `attach_far_simple`: on a simple walk the proper position of the far end is
  that position.
* `param_code`, `pos_code`: a position at the height of the vertex `h` of `Q` has the parameter
  and point of the position with the same edge and height code `h + 1` (the encoding of chord
  records).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt)
open ShotList

variable {Q W : Polygon} {F : Set (Set Point)} {U A d : Set Point} {z w : Point} {σ t₁ t T t' : ℝ}
  {m : ℕ → ℕ} {B K p p' h : ℕ} {hs : List (WPos × WPos)} {y : WPos}

variable {M : Model}

section
variable (hGM : M.GoodModel)
include hGM

/-- **The arc points are off the domain.** -/
theorem hiSet_off (Q : Polygon) (m : ℕ → ℕ) (B K : ℕ) :
    hiSet M Q m B K ⊆ (M.D)ᶜ := by
  intro x hx
  simp only [hiSet, mem_iUnion] at hx
  obtain ⟨j, -, p, t, hp, h0, h1, -, rfl⟩ := hx
  exact (walkAx_of_goodModel hGM).trace p hp t h0 h1

/-- **The exit point is an arc point outside the holes.** -/
theorem exit_lo
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F)
    (hσ : σ = 1 ∨ σ = -1) (hzD : z ∉ M.D) (hini : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U)
    (htop : ∀ C : Chain, M = C.model → z.2 ≤ C.top.2)
    (harr : ∀ a b, M.IsArc F U a b →
      ∃ j < K, M.key Q (ShotList.arcAt m B j).1 = a ∧ M.key Q (ShotList.arcAt m B j).2 = b)
    (hnear : Near M Q hs z) (ht₁ : 0 < t₁) (hout : rayPt z σ t₁ ∉ M.D) :
    ∃ T, 0 < T ∧ T ≤ t₁ ∧ rayPt z σ T ∉ M.D ∧ (∀ t, 0 < t → t < T → rayPt z σ t ∈ U) ∧
      chordOf z σ T ∈ M.Adm ∧
      (∃ p t, M.W.SideAttach (chordOf z σ T) p t ∧ M.W.sidePt p t = rayPt z σ T) ∧
      rayPt z σ T ∈ loSet M Q m B K hs := by
  obtain ⟨T, hT, hTt, hTD, hdomU, hadm, hatt, a, b, harc, hmem⟩ :=
    local_exit hGM hFam hU hσ hzD hini ht₁ hout htop
  refine ⟨T, hT, hTt, hTD, hdomU, hadm, hatt, ?_⟩
  obtain ⟨p, τ, hp, h0, h1, hk, hx⟩ := hmem
  obtain ⟨j, hj, hja⟩ := harr a b harc
  refine ⟨p, τ, hp, h0, h1, ⟨j, hj, by grind [CIn]⟩, fun g hg hin => ?_, hx⟩
  obtain ⟨p', hp', ⟨s₁, a1, a2, e1⟩, s₂, b1, b2, e2⟩ := auto hnear g hg p τ
  exact no_common_edge (walkAx_of_goodModel hGM) hT (fun t h1 h2 => ((Chazelle.Chain.regionsIn_subset hU) (hdomU t h1 h2)).1) hp' a1 a2 b1 b2 e1
    (by rw [e2]; exact hx.symm)

/-- **The first hit of the shot is the first exit of the ray.** -/
theorem firstHit_exit
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F)
    (hσ : σ = 1 ∨ σ = -1) (hzD : z ∉ M.D) (hini : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U)
    (htop : ∀ C : Chain, M = C.model → z.2 ≤ C.top.2)
    (harr : ∀ a b, M.IsArc F U a b →
      ∃ j < K, M.key Q (ShotList.arcAt m B j).1 = a ∧ M.key Q (ShotList.arcAt m B j).2 = b)
    (hnear : Near M Q hs z) (hlo : loSet M Q m B K hs ⊆ A)
    (hhi : A ⊆ hiSet M Q m B K) (hfh : FirstHit A z σ t) :
    rayPt z σ t ∉ M.D ∧ (∀ s, 0 < s → s < t → rayPt z σ s ∈ U) ∧ chordOf z σ t ∈ M.Adm ∧
      (∃ p t', M.W.SideAttach (chordOf z σ t) p t' ∧ M.W.sidePt p t' = rayPt z σ t) := by
  obtain ⟨T⟩ :=
    exit_lo hGM hFam hU hσ hzD hini htop harr hnear hfh.1 (hiSet_off hGM Q m B K (hhi hfh.2.1))
  grind [FirstHit]

/-- **The shot hits** when the ray leaves the domain. -/
theorem not_noHit
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F)
    (hσ : σ = 1 ∨ σ = -1) (hzD : z ∉ M.D) (hini : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U)
    (htop : ∀ C : Chain, M = C.model → z.2 ≤ C.top.2)
    (harr : ∀ a b, M.IsArc F U a b →
      ∃ j < K, M.key Q (ShotList.arcAt m B j).1 = a ∧ M.key Q (ShotList.arcAt m B j).2 = b)
    (hnear : Near M Q hs z) (hlo : loSet M Q m B K hs ⊆ A)
    (ht₁ : 0 < t₁) (hout : rayPt z σ t₁ ∉ M.D) : ¬ NoHit A z σ := by
  intro hno
  obtain ⟨T, hT, -, -, -, -, -, hlo'⟩ := exit_lo hGM hFam hU hσ hzD hini htop harr hnear ht₁ hout
  exact hno T hT (hlo hlo')

end


/-! ## The far end -/

/-- **An attachment at the far end is an arrival position** of the ray. -/
theorem arrival_of_attach (hσ : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (hA : W.SideAttach (chordOf z σ T) p t)
    (hw : W.sidePt p t = rayPt z σ T) : Sweep.Arrival W (rayPt z σ T) σ p t := by
  obtain ⟨hp, h0, h1, -, r, hr, hsec⟩ := hA
  refine ⟨hp, h0, h1, hw, ?_⟩
  set_s_3
  have hmem : rayPt (rayPt z σ T) (-σ) s ∈ chordOf z σ T := by
    rw [rayPt_back]; exact auto (mem_chordOf hσ hT.le).2
  have hne : rayPt (rayPt z σ T) (-σ) s ≠ W.sidePt p t := by
    grind
  have hsl := hsec _ hmem hne (by rw [hw, auto Sweep.dist_rayPt _ _ hs.le]; linarith)
  rw [← hw] at hsl ⊢
  exact (Sweep.sideLeft_rayPt_iff W p t (-σ) one_pos hs).2 hsl

/-- **On a simple walk**, the chord is attached at the proper position of its far end. -/
theorem attach_far_simple (hW : W.Simple)
 (hA : W.SideAttach d p t) (hw : W.sidePt p t = w) (hp' : p' < W.n) (h0 : 0 ≤ t')
    (h1 : t' < 1) (hw' : W.sidePt p' t' = w) : W.SideAttach d p' t' := by
  obtain ⟨rfl, rfl⟩ := FactsInterior.pos_unique hW hA.1 hp' hA.2.1 hA.2.2.1 h0 h1 (hw.trans hw'.symm)
  omega

/-! ## The height code of a chord record -/

/-- **The parameter of a position from the height vertex.** -/
theorem param_code (M : Model) (Q : Polygon)
    (hy : (M.pos Q y).2 = (Q.vtx h).2) : M.param Q ⟨y.edge, h + 1⟩ = M.param Q y := by
  grind [Model.pos, Model.param]

/-- **The point of a position from the height vertex.** -/
theorem pos_code (M : Model) (Q : Polygon)
    (hy : (M.pos Q y).2 = (Q.vtx h).2) : M.pos Q ⟨y.edge, h + 1⟩ = M.pos Q y := by
  grind [Model.pos, param_code]
