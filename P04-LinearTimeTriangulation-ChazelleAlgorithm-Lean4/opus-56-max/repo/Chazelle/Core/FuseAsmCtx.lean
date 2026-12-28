module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmCapStage
public import Chazelle.Core.GranNFBounds

/-!
# WP-F fusion assembly, part 20: the context of the fusion driver

`FCtx P W J H N₁ N₂ A c`: the facts of the precondition of the fusion that the driver keeps
(the junction and normal-form descriptors in the input registers `70000 … 70004`, readable below
`A ≤ allocator`).  It survives every step that keeps these registers and the memory below `A`
(`FCtx.keep`).
-/

namespace Chazelle.Core.FuseAsm

open Programs MergeAsm

@[expose] public section

variable {P : Polygon} {A B W : ℕ} {H : Host} {J : Merge.Junction} {N₁ N₂ : NF} {c c' : Config}

/-- The kept facts of the fusion's precondition. -/
structure FCtx (P : Polygon) (W : ℕ) (J : Merge.Junction) (H : Host) (N₁ N₂ : NF) (A : ℕ)
    (c : Config) : Prop where
  good : P.GoodEnv
  hw : hostWords P.n ≤ W
  jat : JunctionAt c.nmem (c.nreg 70000) (c.nreg 70001) (c.nreg 70002) P.sheared H J
  jwf : JunctionWF P A c.nmem (c.nreg 70000) (c.nreg 70001) (c.nreg 70002)
  simple : J.P.Simple
  gen : SharedGeneric J
  nf₁ : NFWithin c.nmem (c.nreg 70003) A N₁
  nf₂ : NFWithin c.nmem (c.nreg 70004) A N₂
  is₁ : J.left.model.IsNF P.sheared N₁
  is₂ : J.right.model.IsNF P.sheared N₂
  le : A ≤ c.nreg ALLOC

theorem chainDesc_keep {m m' : ℕ → ℕ} {C : Chain}
    (hwf : ChainWF P A m B) (hC : ChainDescAt m B P.sheared H C) (he : sameBelow A m' m) :
    ChainDescAt m' B P.sheared H C ∧ ChainWF P A m' B := by
  obtain_hEb
  have h5 := hwf.1
  exact ⟨auto chainDescAt_copy,
    auto chainWF_copy⟩

section
variable (h : FCtx P W J H N₁ N₂ A c)
include h

theorem FCtx.keep
    (hr : agreesOn r c' c, 70000 ≤ r → r < 70005)
    (hm : sameBelow A c'.nmem c.nmem) (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    FCtx P W J H N₁ N₂ A c' := by
  obtain ⟨hG, hW, ⟨hl, hr', hw⟩, ⟨wl, wr', ww, hreg⟩, hP, hgen, n₁, n₂, i₁, i₂, hle⟩ := h
  have e0 := auto hr 70000
  have e1 := auto hr 70001
  have e2 := auto hr 70002
  rw [← e0] at hl wl
  rw [← e1] at hr' wr'
  rw [← e2] at hw ww hreg
  rwd [← hr] at n₁
  rwd [← hr] at n₂
  obtain ⟨kl, kwl⟩ := chainDesc_keep wl hl hm
  obtain ⟨kr, kwr⟩ := chainDesc_keep wr' hr' hm
  obtain ⟨kw, kww⟩ := chainDesc_keep ww hw hm
  refine ⟨hG, hW, ⟨kl, kr, kw⟩, ⟨kwl, kwr, kww, fun H' hH' => ?_⟩, hP, hgen,
    n₁.transport hm, n₂.transport hm, i₁, i₂, le_trans hle ha⟩
  obtain ⟨-, -, hEb, -⟩ := ww.2 H J.whole hw
  have h5 := ww.1
  have := NFLoc.hostAt_unique hH' (by
      rw [show c'.nmem (c'.nreg 70002) = c.nmem (c'.nreg 70002) by grind]; exact hostAt_agree hw.1 hEb hm)
  subst this
  exact hreg H' hw.1

/-- The side chains in the input registers. -/
theorem FCtx.side :
    ChainDescAt c.nmem (c.nreg 70000) P.sheared H (J.sideChain 0) ∧
      ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70000) ∧
      ChainDescAt c.nmem (c.nreg 70001) P.sheared H (J.sideChain 1) ∧
      ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70001) ∧
      ChainDescAt c.nmem (c.nreg 70002) P.sheared H J.whole ∧
      ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70002) :=
  ⟨h.jat.1, h.jwf.1.mono h.le, h.jat.2.1, h.jwf.2.1.mono h.le, h.jat.2.2, h.jwf.2.2.1.mono h.le⟩
