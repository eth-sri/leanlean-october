module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopLH

/-!
# The sweep (WP-D), stage 2: registers, the model contexts, the model descriptor of `C₂` (RAM)

Registers of stage 2 (all in `S2R`): globals `sw 4000 …`, the origin `sw 4010 …`, the label
procedure and the parent scan `sw 4070 …`.

* `mctx1`: the context of the model of `C₁` (`MD₁`, `CD₁`, `sw 3`) for the local hit;
* `md2Init`: a model descriptor of `C₂` in fresh memory (`gMD2`, `gCD2`), `md2Init_irs`, giving
  `MCtx` for `C₂` (`sw 4`);
* `MCtx.transport`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Registers -/

def gRB : ℕ := sw 4000
def gRC : ℕ := sw 4001
def gMD2 : ℕ := sw 4002
def gCD2 : ℕ := sw 4003
def gTP : ℕ := sw 4005
def gTV : ℕ := sw 4006

attribute [grind =] gRB gRC gMD2 gCD2 gTP gTV

/-! ## The model contexts -/

theorem MCtx.transport {C : Chain} {N : NF} {E md cd nf : ℕ} {c c' : Config}
    (h : MCtx P W C N E md cd nf c)
    (hr : agreesOn r c' c, r = md ∨ r = cd ∨ r = nf ∨ r = TBR ∨ r = TLR)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    MCtx P W C N E md cd nf c' := by
  obtain ⟨hctx, hcd, hmd, hmwf, hm0, hNW, hE, htab, hbig, hTB, hTW⟩ := h
  have rCD := hr cd (Or.inr (Or.inl rfl))
  have rTB := hr TBR (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rcases hmd with ⟨-, H, C', hC', hMC⟩ | ⟨h1, -⟩
  swap
  · omega
  obtain ⟨w1⟩ := auto ShotList.modelDesc_keep
  refine ⟨auto hctx.transport, by rwa [rCD, hr md (Or.inl rfl)],
    by grind [ModelDescAt], by grind, by grind,
    by rw [hr nf (Or.inr (Or.inr (Or.inl rfl)))]; exact hNW.transport (by grind), le_trans hE hA,
    by grind,
    by grind, by rwa [rTB], by rw [rTB, hr TLR (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; omega⟩

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

/-- **The context of the model of `C₁`.** -/
theorem mctx1 (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) :
    MCtx P W J.left N₁ (c₀.nreg TBR) MD₁ CD₁ (sw 3) c := by
  have hTBR : c.nreg TBR = c₀.nreg TBR := auto hI.hin
  have hTLR : c.nreg TLR = c₀.nreg TLR := auto hI.hin
  obtain ⟨md1, md2, md3, md4⟩ := E.md hI
  have hTA := E.hTBR
  refine ⟨E.ctx1' hI, md4, md1, md2, md3, ?_, by have := hI.hA; omega, fun j hj => ?_,
    by rw [hTLR]; exact E.hbig₁, by omega, by rw [hTBR, hTLR]; have := hI.hA; omega⟩
  · rw [auto hI.hin]; exact E.hNT₁.transport fun b hb => auto hI.hm b
  · rw [hTLR] at hj; rwd [hTBR, hI.hm]; exact E.htab j hj

/-! ## The model descriptor of `C₂` -/

/-- **A model descriptor of `C₂`** in fresh memory: `0` and a copy of the chain descriptor of
`C₂` (`sw 21`). -/
def md2Init : Stmt :=
  block [.copyN 244002 9999, .storeN 9999 240610, .addN 9999 9999 240611,
    .copyN 244005 240021,
    .loadN 244006 244005, .storeN 9999 244006, .addN 9999 9999 240611, .addN 244005 244005 240611,
    .loadN 244006 244005, .storeN 9999 244006, .addN 9999 9999 240611, .addN 244005 244005 240611,
    .loadN 244006 244005, .storeN 9999 244006, .addN 9999 9999 240611, .addN 244005 244005 240611,
    .loadN 244006 244005, .storeN 9999 244006, .addN 9999 9999 240611, .addN 244005 244005 240611,
    .loadN 244006 244005, .storeN 9999 244006, .addN 9999 9999 240611, .addN 244005 244005 240611,
    .addN 244003 244002 240611]

/-- The registers `md2Init` writes. -/
def MD2W (r : ℕ) : Prop := r = gMD2 ∨ r = gCD2 ∨ r = gTP ∨ r = gTV

attribute [grind =] MD2W

set_option maxHeartbeats 4000000 in
theorem md2Init_exec (c : Config) (hw : WordsBounded W c) (k0 : c.nreg 240610 = 0)
    (k1 : c.nreg 240611 = 1) (hroom : c.nreg 9999 + 6 ≤ W) (hB : c.nreg 240021 + 5 ≤ c.nreg 9999) :
    runsEq P W md2Init c 25 c', c'.nreg 9999 = c.nreg 9999 + 6 ∧ c'.nreg 244002 = c.nreg 9999 ∧
      c'.nreg 244003 = c.nreg 9999 + 1 ∧
      keeps c' c [9999, 244002, 244003, 244005, 244006] ∧
      c'.nmem (c.nreg 9999) = 0 ∧
      (∀ j, j < 5 → c'.nmem (c.nreg 9999 + 1 + j) = c.nmem (c.nreg 240021 + j)) ∧
      sameBelow (c.nreg 9999) c'.nmem c.nmem ∧
      sameRest c' c := by
  exec_block_script
  refine ⟨rfl, by grind, by config_simp, by grind, fun r h1 h2 h3 h4 h5 => ?_,
    ?_, fun j hj => ?_, fun a ha => ?_, rfl, rfl, rfl⟩
  · simp [upd, h1, h2, h3, h4, h5]
  · simp only [upd]; grind
  · simp only [upd]
    interval_cases j <;> split_ifs <;> first | omega | grind
  · simp only [upd]; grind

/-- **The model descriptor of `C₂`** as a run step: the context of the model of `C₂` at
`gMD2, gCD2, sw 4`. -/
theorem md2Init_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hroom : c.nreg ALLOC + 25 ≤ W) :
    IRS P W c₀ md2Init c 25 (fun c' => MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c' ∧
      (agreesOn r c' c, ¬ MD2W r → r ≠ ALLOC) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hK := E.hK.fix hI
  have hctx := E.ctx2' hI
  obtain ⟨hG, hWh, hwf, ⟨H, hC, hreg⟩, hPs, hWm⟩ := hctx
  obtain ⟨c', k, ex, hk, a1, a2, a3, hreg', m0, mc, mlo, rr, rm, ro⟩ :=
    auto md2Init_exec (P := P) c hI.hw hK.1 hK.2.1 _ hwf.1
  have a1' : c'.nreg ALLOC = c.nreg ALLOC + 6 := a1
  have a2' : c'.nreg gMD2 = c.nreg ALLOC := a2
  have a3' : c'.nreg gCD2 = c.nreg ALLOC + 1 := a3
  have mlo' : sameBelow (c.nreg ALLOC) c'.nmem c.nmem := mlo
  obtain ⟨hMD, hMWF, hCD⟩ := auto SweepRam.modelDesc_of_copy (E' := c'.nreg ALLOC) hwf hC
    le_rfl mlo' m0 mc
  have hTBR : c'.nreg TBR = c₀.nreg TBR := by
    rwd [hreg']
    exact auto hI.hin
  have hTLR : c'.nreg TLR = c₀.nreg TLR := by
    rwd [hreg']
    exact auto hI.hin
  have hTA := E.hTBR
  have hmem : sameBelow (c₀.nreg ALLOC) c'.nmem c₀.nmem := fun a ha => by
    rw [mlo a (by have := hI.hA; grind)]; exact hI.hm a ha
  refine ⟨c', k, ex, by omega, by
      refine ⟨ex.wb_right, fun q hq => ?_, auto le_trans hI.hA, hmem, fun a ha => by rw [rm]; exact hI.hrm a ha⟩
      unfold IFix at hq
      rwd [hreg']
      exact auto hI.hin q, ⟨fun r hr hra => ?_, by grind, ro, by grind⟩, ?_, fun r hr hra => ?_, by grind⟩
  · have : ¬ (240000 ≤ r ∧ r < 250000) := by grind
    exact auto hreg' r
  · refine ⟨⟨hG, hWh, ?_, ⟨H, ?_, hreg⟩, hPs, hWm⟩, by omega, by grind,
      by grind, by grind, by rw [show c'.nreg (sw 4) = c₀.nreg (sw 4) by
                                 rwd [hreg']
                                 exact auto hI.hin]; exact E.hNT₂.transport (by grind), by have := hI.hA; omega, fun j hj => ?_, by rw [hTLR]; exact E.hbig₂,
      by omega, by rw [hTBR, hTLR]; have := hI.hA; omega⟩
    · rw [a3']; exact hMWF.2 m0
    · rwa [a3']
    · rw [hTLR] at hj; rwd [hTBR, hmem]; exact E.htab j hj
  · unfold MD2W gMD2 gCD2 gTP gTV sw at hr
    exact auto hreg' r
