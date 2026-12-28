module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvCand
public import Chazelle.Core.SweepEvMap4
public import Chazelle.Core.SweepMachine5
public import Chazelle.Core.RestoreTShot
public import Chazelle.Core.SweepEvSpec
public import Chazelle.Core.SweepEvMapR

/-!
# The sweep (WP-D), stage 3: the facts of an accepted candidate (mathematics)

* `arrival_unique`: a genuine hit of `C₁` has one arrival position;
* `posW_of_inner`: a position of the walk of `C` strictly inside the box height band is a
  `PosW` position;
* `CandOK`: the accepted candidate data; `candOK_of`: from the checks of the RAM.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

variable {a : Point} {σ τ t t' : ℝ} {p p' e h pA hN : ℕ} {P : Polygon}

variable {J : Merge.Junction}

/-- **A genuine hit has one arrival position.** -/
theorem arrival_unique {C : Chain} (hP : C.P.Simple) (ha : a.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1) (hg : Genuine C a σ τ)
    (hA : Arrival C.model.W (rayPt a σ τ) σ p t)
    (hA' : Arrival C.model.W (rayPt a σ τ) σ p' t') : p = p' ∧ t = t' := by
  obtain ⟨hτ, hdom, hwD⟩ := hg
  set w := rayPt a σ τ with hw
  have hback : ∀ s, rayPt w (-σ) s = rayPt a σ (τ - s) := by grind
  have hfree : C.FreeAt w (-σ) := by
    filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
    grind
  obtain ⟨hT, -⟩ := Merge.hit_of_freeAt C (by grind) (by grind) hfree
  have att : ∀ {q : ℕ} {u : ℝ}, Arrival C.model.W w σ q u →
      C.model.W.SideAttach (C.shoot w (-σ)) q u := by
    intro q u h
    obtain ⟨hq, hu0, hu1, hpt, hsec⟩ := h
    have he' := Merge.shoot_mem_augChords C (by grind) hwD (by grind) hfree
    have hev' := (show ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∈ C.shoot w (-σ) by
        filter_upwards_Ioo_mem_nhdsGT
        unfold Chain.shoot
        rw [Geometry.mem_segment_iff_lerp]
        refine ⟨s / C.hitParam w (-σ), div_nonneg hs.1.le hT.le, (div_le_one hT).2 hs.2.le, ?_⟩
        grind)
    rw [← hpt] at hsec hev' he'
    have := auto sideAttach_of_along C hP he' hq hu0 hu1 _ hsec hev'
    grind
  exact (FactsChain.walkAx C hP).attach_unique (auto Merge.shoot_mem_augChords C) (att hA) (att hA') (by rw [hA.2.2.2.1, hA'.2.2.2.1])

/-- **A walk position strictly inside the height band of the box** is a `PosW` position. -/
theorem posW_of_inner (he : e < J.whole.model.W.n)
    (hpp : J.whole.model.ProperPos P.sheared P.n ⟨e, h⟩)
    (hy : |(J.whole.model.pos P.sheared ⟨e, h⟩).2| < J.whole.radius) : P.PosW J e h := by
  refine ⟨he, hpp, fun h0 => ?_⟩
  by_contra h6
  push Not at h6
  subst h0
  rw [show J.whole.model.pos P.sheared ⟨e, 0⟩ = J.whole.model.W.vtx e by
      show Polygon.sidePt _ _ (J.whole.model.param P.sheared ⟨e, 0⟩) = _
      grind [Polygon.sidePt, Model.param], Restore.chain_box_vtx_abs J.whole h6] at hy
  grind

/-- **An accepted candidate**: the chord of `C` seen from `a` in the direction `σ` belongs to
`F₂⁺`, ends at the position `(e, h)` of the `C₁` part, before the far end of the chord of `C₂`. -/
def CandOK (P : Polygon) (J : Merge.Junction) (S₂ : Set (Set Point)) (a : Point) (σ : ℝ)
    (e h : ℕ) : Prop :=
  J.whole.FreeAt a σ ∧ J.whole.shoot a σ ∈ J.F₂plus S₂ ∧
    J.whole.model.W.SideAttach (J.whole.shoot a σ) e
      (J.whole.model.param P.sheared ⟨e, h⟩) ∧
    J.whole.model.W.sidePt e (J.whole.model.param P.sheared ⟨e, h⟩) =
      rayPt a σ (J.whole.hitParam a σ) ∧
    (Lst J) ≤ J.oW (e + J.whole.model.param P.sheared ⟨e, h⟩) ∧ P.PosW J e h ∧
    J.whole.hitParam a σ < J.right.hitParam a σ

/-- `b₁ < n₁`. -/
theorem b₁_lt : b₁ J < J.left.model.W.n := by
  have := tpos_lt J.left J.m₁
  have hn := cm_n J.left
  grind [b₁]

/-- **The checks of the RAM give an accepted candidate.** -/
theorem candOK_of (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {c : Set Point} (hc : c ∈ S₂)
 (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared) (ha₁ : a.2 ≤ J.left.top.2)
    (hg : Genuine J.left a σ τ) (hlt : τ < (Merge.rend c).1 - (Merge.lend c).1)
    (hpA : pA < J.left.model.W.n)
    (hpp : J.left.model.ProperPos P.sheared P.n ⟨pA, hN⟩)
    (hnorm : hN = 0 ↔ J.left.model.param P.sheared ⟨pA, hN⟩ = 0)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ pA
      (J.left.model.param P.sheared ⟨pA, hN⟩))
    (hMV : SweepEv.MVal J ((pA + J.left.model.W.n - b₁ J) % J.left.model.W.n) hN) :
    CandOK P J S₂ a σ (mEdge J ((pA + J.left.model.W.n - b₁ J) % J.left.model.W.n))
      hN := by
  set n₁ := J.left.model.W.n with hn₁
  set d := (pA + n₁ - b₁ J) % n₁ with hd
  set t := J.left.model.param P.sheared ⟨pA, hN⟩ with ht
  have hb := (b₁_lt (J := J))
  have hpd : (b₁ J + d) % n₁ = pA := by
    rw [hd, Nat.add_mod_mod, show b₁ J + (pA + n₁ - b₁ J) = pA + n₁ by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hpA]
  obtain ⟨h1, h2, h3⟩ := hMV
  have hMV' : d < E₁ J ∧ ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ) ∧
      ¬ (0 < J.lδ ∧ d = lL1 J ∧ t ≠ 0) :=
    by grind
  rw [← hpd] at hA
  obtain ⟨hfree, hhit, hmem, hS, hpt, hO⟩ := auto cand_sound
  have_hσ_2
  obtain ⟨-, ha₂, -, hR, -⟩ := right_hit_end (hS₂ hc) ha
  have hpar : J.whole.model.param P.sheared ⟨mEdge J d, hN⟩ = t := by
    rcases hpp.1.lt_or_eq with htp | ht0
    · rw [param_corr hP ⟨h1, h2, by grind⟩ htp, hpd]
    grind [Model.param]
  have hn := cm_n J.whole
  rw [← hpar] at hS hpt hO
  refine ⟨hfree, hmem, hS, by grind, ?_, posW_of_inner (by exact auto Nat.mod_lt)
    ⟨by rw [hpar]; exact hpp.1, by rw [hpar]; exact hpp.2.1, hpp.2.2⟩ ?_, ?_⟩
  · rw [hO]
    have : 0 ≤ J.whole.model.param P.sheared ⟨mEdge J d, hN⟩ := by rw [hpar]; exact hpp.1
    linarith
  · show |(J.whole.model.W.sidePt (mEdge J d)
      (J.whole.model.param P.sheared ⟨mEdge J d, hN⟩)).2| < J.whole.radius
    rw [hpt, rayPt_snd, show J.whole.radius = J.right.radius from rfl]
    exact lt_of_le_of_lt (J.right.abs_le_coordBound_of_mem_set haR).2 J.right.coordBound_lt_radius
  grind

/-- **The `C₁` part is read within one turn of the walk of `C₁`.** -/
theorem E₁_le (hP : J.P.Simple) : E₁ J ≤ J.left.model.W.n := by
  have hn := cm_n J.whole
  have hn₁ := cm_n J.left
  have_hm1_2
  by_cases hVNT : VNotTop J
  · have hlen : Lst J + llen J = J.whole.model.W.n := by
      rw [Lst_rlen]; exact rlen_add_llen J hVNT
    grind [llen, Merge.Junction.lδ, E₁]
  · obtain ⟨-, hδ0, -⟩ := nvt_left J hP hVNT
    unfold E₁
    by_cases hbox : Lst J < lOff J
    · obtain ⟨-, hlo⟩ := caseB_facts J hbox
      have_hm
      omega
    · obtain ⟨hτs⟩ := caseC_facts J hVNT hbox
      have_hm
      omega
