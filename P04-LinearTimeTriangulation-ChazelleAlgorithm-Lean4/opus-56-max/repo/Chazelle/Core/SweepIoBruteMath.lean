module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSpec
public import Chazelle.Core.MergeAsmDesc

/-!
# The sweep RAM (WP-D), answers: shots from a symbolic point, the mathematics

The brute-force shot (`BruteSpec`) and the label shots (`Lab0Spec`) shoot from the query point
`z`, a point strictly inside the box that is not a walk point of the chain model, at lists of arcs
of a normal form.

* `key_in_arc`: every positive walk key lies in the closed arc of an arc record (a cut key starts
  the arc of the region faced just after it, `WalkAx.attach_face`; another key is inside the arc
  of some region, `exists_arc_around`).
* `exit_in_arcs`: the exit point of a free ray (below the top) is a walk point whose key lies in
  the closed arc of an arc record (the walk position is found as in `Sweep.local_shoot`).
* `mem_dom_of`, `walk_ne_of_dom`, `innerPt_box`: a point strictly inside the box, below the top
  and off the chain is in the domain, is not a walk point, and is an inner point of the model.
* `walk_hit_onCB`: a walk position at a height not above the top is a point of the chain or of the box.
* `AEnv.ctxL`, `AEnv.ctxR`, `AEnv.mdL`, `AEnv.mdR`: the chain descriptors at `sw 20`, `sw 21`
  and the model descriptors at `sw 30`, `sw 31` of the answer phase.
-/

namespace Chazelle.Core.SweepIo

open Set Filter Topology Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Geometry (lerp point_ext)

@[expose] public section

/-! ## Walk keys and arcs -/

variable {Q : Polygon} {N : NF} {p n B d : ℕ} {t σ : ℝ} {z : Point}

section
variable (C : Chain)

/-- **Every positive walk key lies in the closed arc of an arc record** of a valid normal form of
a chain model. -/
theorem key_in_arc (hP : C.P.Simple)
    (hN : C.model.IsNF Q N) (hkey : 0 < p + t) :
    ∃ j < N.arcs.length, ShotList.CIn (C.model.key Q (N.arc j).s)
      (C.model.key Q (N.arc j).e) (p + t) := by
  set M := C.model with hMd
  set F := N.F M Q with hFd
  have hGM : M.GoodModel := auto Or.inl
  have hFam : M.ChordFamily Q F := hN.1
  obtain_hRC
  have ofArc : ∀ U ∈ M.regions F, ∀ a b, M.IsArc F U a b →
      ∃ j < N.arcs.length, M.key Q (N.arc j).s = a ∧ M.key Q (N.arc j).e = b := by
    intro U hU a b harc
    obtain ⟨r, hr, hrU⟩ := hRC.2.2 U hU
    rw [← hrU] at harc
    obtain ⟨j, hj, -, hs⟩ := hArcs.2.2.1 r hr a b harc
    grind
  by_cases hcut : M.IsCut F (p + t)
  · obtain ⟨c, hc, p', t', hAc, hk⟩ := hcut
    obtain ⟨U, -, -, r, hU, -, -, harc, -⟩ := (walkAx_of_goodModel hGM).attach_face hFam.2.1 hFam.1 hc hAc
    grind [ShotList.CIn]
  · obtain ⟨U⟩ := auto exists_arc_around
    grind [ShotList.CIn]

/-- **The exit point of a free ray** (at a height not above the top) is a walk point whose key
lies in the closed arc of an arc record. -/
theorem exit_in_arcs (hP : C.P.Simple)
    (hN : C.model.IsNF Q N) (hσ : σ = 1 ∨ σ = -1)
    (hz : z.2 ≤ C.top.2) (hf : C.FreeAt z σ) :
    ∃ p, ∃ t, p < C.model.W.n ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∃ j < N.arcs.length, ShotList.CIn (C.model.key Q (N.arc j).s)
        (C.model.key Q (N.arc j).e) (p + t)) ∧
      lerp (C.model.wa p) (C.model.wb p) t = rayPt z σ (C.hitParam z σ) := by
  obtain ⟨hT, hwD, hdom⟩ := auto Merge.hit_of_freeAt C
  set T := C.hitParam z σ with hTdef
  set w := rayPt z σ T with hw
  -- the height is inside the box
  have hzR : |z.2| < C.radius := by
    have_C
  -- the hit point is on the chain or on a vertical side of the box
  obtain ⟨p, t, hp, ht, ht1, hpt, -⟩ :=
    auto C.sideSees_chordEnd hP C.sideBeta (show w ≠ rayPt w (-σ) (T / 2) by
      grind) _ (by
      intro_s_3
      exact hdom _ (by nlinarith [hs.2]) (by nlinarith [hs.1])) (by
      rcases_not_mem_dom_iff
      · right
        refine ⟨le_antisymm ?_ ?_, by grind⟩
        · by_contra hgt
          push Not at hgt
          set_ε
          have h2 : |w.1| ≤ |(rayPt z σ (T - ε)).1| + ε := by
            rw_1
            grind
          grind
        · by_contra hlt
          push Not at hlt
          exact h ⟨hlt, by grind⟩
      grind)
  have hpt' : C.model.W.sidePt p t = w := hpt
  obtain ⟨j⟩ := key_in_arc C hP hN (by
      by_contra hle
      push Not at hle
      have_hp0
      have ht0 : t = 0 := by
        grind
      subst hp0 ht0
      have := congrArg Prod.snd (hpt'.symm.trans (show C.model.W.sidePt 0 0 = C.slitTop by
          rw [Chazelle.Chain.sidePt_zero]; rfl))
      simp only [hw, rayPt_snd, Chain.slitTop] at this
      rw [this, abs_of_pos C.radius_pos] at hzR
      grind)
  exact ⟨p, t, hp, ht, ht1.le, by grind, hpt'⟩

/-! ## A point strictly inside the box -/

/-- A point strictly inside the box, not above the top and off the chain is in the domain. -/
theorem mem_dom_of (hz : z.2 ≤ C.top.2) (h1 : |z.1| < C.radius)
    (h2 : |z.2| < C.radius) (hzC : z ∉ C.set) : z ∈ C.dom := by
  by_contra h
  rcases (Merge.not_mem_dom_iff C hz).1 h with h' | h'
  · exact h' ⟨h1, h2⟩
  grind

/-- A point of the domain is not a walk point. -/
theorem walk_ne_of_dom (hP : C.P.Simple) (hz : z ∈ C.dom)
    (hp : p < C.model.W.n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lerp (C.model.wa p) (C.model.wb p) t ≠ z := fun h =>
  (FactsChain.walkAx C hP).trace p hp t ht0 ht1
    (by rwa [show C.model.W.sidePt p t = z from h])

/-- **A point strictly inside the box is an inner point** of the chain model. -/
theorem innerPt_box (h1 : |z.1| < C.radius) (h2 : |z.2| < C.radius) :
    C.model.InnerPt z := by
  have_v1

/-- **A walk position not above the top** is a point of the chain or of the box. -/
theorem walk_hit_onCB (Q : Polygon) {x : WPos}
    (he : x.edge < C.model.W.n) (hp : C.model.ProperPos Q n x)
    (hy : (C.model.pos Q x).2 ≤ C.top.2) : C.OnCB (C.model.pos Q x) := by
  refine walk_pos_good C Q he hp (fun h5 => ?_) fun h6 => ?_
  · exact absurd hy (not_le.2 (slit_above C Q hp (Or.inl h5)))
  · by_contra h0
    exact absurd hy (not_le.2 (slit_above C Q hp (Or.inr ⟨h6, lt_of_le_of_ne hp.1 (Ne.symm h0)⟩)))

end

/-! ## Descriptors of the answer phase -/

section Env

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ c : Config}

section
variable (hA : AEnv P W X Ok J H N₁ N₂ E c₀)
include hA

/-- The host of the junction is regular. -/
theorem AEnv.hostReg : HostRegular P.n H := by
  obtain ⟨-, -, -, -, hJ, hwf, -⟩ := hA.hst
  exact hwf.2.2.2 H hJ.2.2.1

/-- **The chain descriptor of `C₁`** at `sw 20`. -/
theorem AEnv.ctxL (hI : IInv W c₀ c) :
    ChainCtx P W c (sw 20) J.left := by
  obtain ⟨-, -, -, -, -, -, d20, w20, -⟩ := hA.hst
  have hWm := hA.hWm
  change 2 * (J.m₁ + J.m₂) + 7 ≤ W at hWm
  have h0 : ChainCtx P W c₀ (sw 20) J.left :=
    ⟨hA.hG, hA.hWh, w20, ⟨H, d20, hA.hostReg⟩, hA.hP, by grind [Merge.Junction.left]⟩
  exact h0.transport (auto hI.hin) hI.hm hI.hA

/-- **The chain descriptor of `C₂`** at `sw 21`. -/
theorem AEnv.ctxR (hI : IInv W c₀ c) :
    ChainCtx P W c (sw 21) J.right := by
  obtain ⟨-, -, -, -, -, -, -, -, d21, w21, -⟩ := hA.hst
  have hWm := hA.hWm
  change 2 * (J.m₁ + J.m₂) + 7 ≤ W at hWm
  have h0 : ChainCtx P W c₀ (sw 21) J.right :=
    ⟨hA.hG, hA.hWh, w21, ⟨H, d21, hA.hostReg⟩, hA.hP, by grind [Merge.Junction.right]⟩
  exact h0.transport (auto hI.hin) hI.hm hI.hA

end

/-- The facts about a copied model descriptor at a run configuration. -/
def MdFacts (P : Polygon) (c : Config) (B : ℕ) (H : Host) (C : Chain) : Prop :=
  c.nmem B = 0 ∧ ChainDescAt c.nmem (B + 1) P.sheared H C ∧
    ModelDescWF P (c.nreg ALLOC) c.nmem B ∧ ModelDescAt c.nmem B P.sheared C.model

/-- A model descriptor copied from a chain descriptor, transported to a run configuration. -/
theorem mdFacts_of {C : Chain} (hI : IInv W c₀ c)
    (hd : ChainDescAt c₀.nmem d P.sheared H C) (hwf : ChainWF P (c₀.nreg ALLOC) c₀.nmem d)
    (hmd : ModelDescAt c₀.nmem B P.sheared C.model)
    (hmw : ModelDescWF P (c₀.nreg ALLOC) c₀.nmem B)
    (hcp : ∀ j, j < 5 → c₀.nmem (B + 1 + j) = c₀.nmem (d + j)) : MdFacts P c B H C := by
  obtain ⟨h0, -⟩ := Restore.chainDesc_of hmd rfl
  obtain ⟨-, -, hEb, -⟩ := hwf.2 H C hd
  obtain ⟨hmd', hmw', hC', h0'⟩ := MergeAsm.modelDesc_agree hmw h0 (auto MergeAsm.chainDescAt_copy) hI.hm
  exact ⟨h0', hC', hmw'.mono hI.hA, hmd'⟩

section
variable (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hI : IInv W c₀ c)
include hA hI

/-- **The model descriptor of `C₁`** at `sw 30`. -/
theorem AEnv.mdL :
    MdFacts P c (c.nreg (sw 30)) H J.left := by
  obtain_d20
  rw [auto hI.hin]
  exact mdFacts_of hI d20 w20 d30 w30 hA.hmd₁

/-- **The model descriptor of `C₂`** at `sw 31`. -/
theorem AEnv.mdR :
    MdFacts P c (c.nreg (sw 31)) H J.right := by
  obtain_d21
  rw [auto hI.hin]
  exact mdFacts_of hI d21 w21 d31 w31 hA.hmd₂
