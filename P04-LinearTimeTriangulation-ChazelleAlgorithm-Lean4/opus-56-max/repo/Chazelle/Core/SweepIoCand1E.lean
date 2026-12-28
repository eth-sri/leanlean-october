module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand1M
public import Chazelle.Core.SweepRamInit
public import Chazelle.Core.RestoreTKey
public import Chazelle.Core.MergeAsmDesc
public import Chazelle.Core.SweepIoBruteMath

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, the environment

From `AEnv` at the base `c₀` and `IInv`: the chain contexts of `C₂` (`sw 21`), `C₁` (`sw 20`) and
`C` (`sw 2`), and the local-hit contexts of the models of `C₂` and `C₁` with the model descriptors
`sw 31`, `sw 30` (`lctxR`, `lctxL`; the chain descriptors at `sw 31 + 1`, `sw 30 + 1` are copies of
those at `sw 21`, `sw 20`, `AEnv.hmd₂`, `AEnv.hmd₁`).  `q1_facts`: the facts of a side-1 query.
-/

namespace Chazelle.Core.SweepIo

open Set Programs SweepRam Sweep
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ c : Config}

namespace AEnv
variable (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hI : IInv W c₀ c)
omit hA in
include hI in
theorem fixr {r : ℕ} (hr : IFix r) : c.nreg r = c₀.nreg r := hI.hin r hr

include hA in
theorem hreg : HostRegular P.n H := by
  obtain_hJ
  exact hJWF.2.2.2 H hJ.2.2.1



include hA hI in
theorem ctxW : ChainCtx P W c (sw 2) J.whole := by
  obtain_hJ
  obtain ⟨hC, hw⟩ := chainDesc_keep hJWF.2.2.1 hJ.2.2 (hI.hm) hI.hA
  rw [← fixr hI (by grind)] at hC hw
  exact ⟨hA.hG, hA.hWh, hw, ⟨H, hC, hA.hreg⟩, hA.hP, hA.hWm⟩

set_option hygiene false

local macro "have_hTB" : tactic => `(tactic| (
    have hTB := fixr hI (show IFix TBR by unfold IFix TBR sw; omega)
    have hTL := fixr hI (show IFix TLR by unfold IFix TLR sw; omega)))

include hA hI in
/-- The local-hit context of the model of `C₂`. -/
theorem lctxR (h1 : c.nreg lMD = c₀.nreg (sw 31)) (h2 : c.nreg lCD = c₀.nreg (sw 31) + 1)
    (h3 : c.nreg lNF = c₀.nreg (sw 4)) : LCtx P W J.right N₂ E c := by
  obtain_d21
  obtain ⟨-, -, hEb, -⟩ := w21.2 H J.right d21
  have hcd :=
    auto MergeAsm.chainDescAt_copy d21 hEb _ (hA.hmd₂)
  have hmwf : ModelDescWF P (c₀.nreg ALLOC) c₀.nmem (c₀.nreg (sw 31)) := by omega
  have_hm_4
  obtain ⟨hC⟩ := chainDesc_keep (auto MergeAsm.chainWF_copy w21 d21 _ (hA.hmd₂)
        (by have := w31.1; omega)) hcd hm hI.hA
  obtain ⟨mwfc, m0c, mdc⟩ := ShotList.modelDesc_keep hmwf (by
      rcases d31 with ⟨h, -⟩ | ⟨-, -, hM⟩
      · omega
      · exact absurd hM (Restore.chainModel_ne_interior _ _)) hcd hm hI.hA
  have_hTB
  refine
    { hG := hA.hG
      hWh := hA.hWh
      hctx := ⟨hA.hG, hA.hWh, by grind, ⟨H, by rwa [h2], hA.hreg⟩,
        hA.hP, by have := hA.hWm; grind [Merge.Junction.right, Merge.Junction.whole]⟩
      hcd := by omega
      hmd := by grind [ModelDescAt]
      hmwf := by grind
      hm0 := by grind
      hP := hA.hP
      hNW := by rw [h3]; exact hA.hN₂.transport (fun a ha => hm a (by have := hA.hE; omega))
      hE := by have := hA.hE; have := hI.hA; omega
      hNF := hA.hNF₂
      htab := fun j hj => by
        rw [hTL] at hj; rw [hTB, hm _ (by have := hA.hTW; omega)]; exact hA.htab j hj
      hbig := by rw [hTL]; exact hA.hbig₂
      hTB := by rw [hTB]; exact hA.hTB
      hTW := by rw [hTB, hTL]; have := hA.hTW; have := hI.hA; omega }

include hA hI in
/-- The local-hit context of the model of `C₁`. -/
theorem lctxL (h1 : c.nreg lMD = c₀.nreg (sw 30)) (h2 : c.nreg lCD = c₀.nreg (sw 30) + 1)
    (h3 : c.nreg lNF = c₀.nreg (sw 3)) : LCtx P W J.left N₁ E c := by
  obtain_d20
  obtain ⟨-, -, hEb, -⟩ := w20.2 H J.left d20
  have hcd :=
    auto MergeAsm.chainDescAt_copy d20 hEb _ (hA.hmd₁)
  have hmwf : ModelDescWF P (c₀.nreg ALLOC) c₀.nmem (c₀.nreg (sw 30)) := by omega
  have_hm_4
  obtain ⟨hC⟩ := chainDesc_keep (auto MergeAsm.chainWF_copy w20 d20 _ (hA.hmd₁)
        (by have := w30.1; omega)) hcd hm hI.hA
  obtain ⟨mwfc, m0c, mdc⟩ := ShotList.modelDesc_keep hmwf (by
      rcases d30 with ⟨h, -⟩ | ⟨-, -, hM⟩
      · omega
      · exact absurd hM (Restore.chainModel_ne_interior _ _)) hcd hm hI.hA
  have_hTB
  refine
    { hG := hA.hG
      hWh := hA.hWh
      hctx := ⟨hA.hG, hA.hWh, by grind, ⟨H, by rwa [h2], hA.hreg⟩,
        hA.hP, by have := hA.hWm; grind [Merge.Junction.left, Merge.Junction.whole]⟩
      hcd := by omega
      hmd := by grind [ModelDescAt]
      hmwf := by grind
      hm0 := by grind
      hP := hA.hP
      hNW := by rw [h3]; exact hA.hN₁.transport (fun a ha => hm a (by have := hA.hE; omega))
      hE := by have := hA.hE; have := hI.hA; omega
      hNF := hA.hNF₁
      htab := fun j hj => by
        rw [hTL] at hj; rw [hTB, hm _ (by have := hA.hTW; omega)]; exact hA.htab j hj
      hbig := by rw [hTL]; exact hA.hbig₁
      hTB := by rw [hTB]; exact hA.hTB
      hTW := by rw [hTB, hTL]; have := hA.hTW; have := hI.hA; omega }

end AEnv

/-- **The facts of a side-1 query** at the candidate step. -/
theorem q1_facts {z : Point} (hq : QState P J 1 z c) :
    J.right.model.pos P.sheared ⟨c.nreg qE, c.nreg qH⟩ = z ∧
      c.nreg qE < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n ⟨c.nreg qE, c.nreg qH⟩ ∧
      |z.2| < J.right.radius ∧ z.2 ≤ J.right.top.2 ∧
      PosClass J.right P.sheared ⟨c.nreg qE, c.nreg qH⟩ ∧
      LHGeo P J.right ⟨c.nreg qE, c.nreg qH⟩ (c.nreg qD) ∧
      (dirOf (c.nreg qD) = 1 ∨ dirOf (c.nreg qD) = -1) ∧ 1 ≤ c.nreg qH ∧ c.nreg qH ≤ P.n ∧
      (P.sheared.vtx (c.nreg qH - 1)).2 = z.2 := by
  have_hQn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hq.hq
  have hz := hq.hz
  have hht := hq.hht
  simp only [sideChain_one] at h1 h4 h5 h6 h7 hz hht
  have hσ : dirOf (c.nreg qD) = 1 ∨ dirOf (c.nreg qD) = -1 := SweepPrim.dirOf_cases _
  have habs :=
    query_abs h1 h4 h5 h6 hσ (by grind)
  have hpc := posClass_of h1 h4 h5 habs (Or.inl h6)
  grind [Core.Model.ProperPos, LHGeo]
