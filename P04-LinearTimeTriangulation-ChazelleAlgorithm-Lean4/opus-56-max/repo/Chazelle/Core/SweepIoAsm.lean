module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSpec2
public import Chazelle.Core.SweepRamStage0

/-!
# The sweep RAM (WP-D), the assembly (piece I), part 1: transports

Facts of the stage outputs survive later steps that keep the memory below the allocator, grow the
allocator and keep the relevant registers:

* `st0S_md`, `st0S_transport`: the stage-0 state `St0S` (with new model descriptors, or as is);
* `out_transport`: the outputs of stages 2/3 (`SweepEv.Out`);
* `aenv_transport`: the environment of the answer phase (`AEnv`), along the frame of an
  initialisation (`InitSpec`) and of the write of `sw 11`.
-/

namespace Chazelle.Core.SweepIo

open Programs SweepRam Sweep

@[expose] public section

variable {m m' : ℕ → ℕ} {D E E' b0 b1 b2 : ℕ} {H : Host} {J : Merge.Junction} {c c' : Config}
  {N₂ N₁ : NF}

variable {P : Polygon} {W : ℕ}

/-! ## Descriptors -/

/-- A model descriptor survives a change of the memory above its bound. -/
theorem asm_modelDesc {M : Model}
    (hd : ModelDescAt m D P.sheared M) (hwf : ModelDescWF P E m D)
    (he : sameBelow E m' m) (hE : E ≤ E') :
    ModelDescAt m' D P.sheared M ∧ ModelDescWF P E' m' D := by
  rcases_hd

/-- A junction survives a change of the memory above its bound. -/
theorem asm_junction
    (hJ : JunctionAt m b0 b1 b2 P.sheared H J) (hwf : JunctionWF P E m b0 b1 b2)
    (he : sameBelow E m' m) (hE : E ≤ E') :
    JunctionAt m' b0 b1 b2 P.sheared H J ∧ JunctionWF P E' m' b0 b1 b2 := by
  obtain ⟨wl, wr', ww, hreg⟩ := hwf
  obtain ⟨j0, w0⟩ := chainDesc_keep wl hJ.1 he hE
  obtain ⟨j1, w1⟩ := chainDesc_keep wr' hJ.2.1 he hE
  obtain ⟨j2, w2⟩ := chainDesc_keep ww hJ.2.2 he hE
  refine ⟨⟨j0, j1, j2⟩, w0, w1, w2, fun H' hH' => ?_⟩
  rw [he _ (by have := ww.1; omega)] at hH'
  obtain ⟨-, -, hEb, -⟩ := ww.2 H J.whole hJ.2.2
  rw [NFLoc.hostAt_unique hH' (ShotList.hostAt_agree hJ.2.2.1 hEb he)]
  exact hreg H hJ.2.2.1

/-! ## The stage-0 state -/

section
variable (h : SweepEv.St0S P c H J)
include h

/-- **`St0S` with new model descriptors.** -/
theorem st0S_md
    (hr : ∀ j, j < 96 → j ≠ 11 → j ≠ 30 → j ≠ 31 → c'.nreg (sw j) = c.nreg (sw j))
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC)
    (md30 : ModelDescAt c'.nmem (c'.nreg (sw 30)) P.sheared J.left.model)
    (w30 : ModelDescWF P (c'.nreg ALLOC) c'.nmem (c'.nreg (sw 30)))
    (md31 : ModelDescAt c'.nmem (c'.nreg (sw 31)) P.sheared J.right.model)
    (w31 : ModelDescWF P (c'.nreg ALLOC) c'.nmem (c'.nreg (sw 31))) :
    SweepEv.St0S P c' H J := by
  obtain ⟨h90, h91, h92, h93, hJ, hwf, d20, w20, d21, w21, h23, h24, h40, h45, h33, h34, h35,
    -, -⟩ := h
  obtain ⟨hJ'⟩ := auto asm_junction
  obtain ⟨d20'⟩ := chainDesc_keep w20 d20 hm hA
  obtain ⟨d21'⟩ := chainDesc_keep w21 d21 hm hA
  refine ⟨by grind,
    by grind,
    by grind,
    by grind, ?_, ?_, ?_, ?_, ?_, ?_,
    by grind,
    by grind,
    by grind,
    by grind,
    by grind,
    by grind,
    by grind, md30, w30, md31, w31⟩
  all_goals grind

/-- **`St0S` survives** a step keeping `sw 0 … 99`, the memory below the allocator, and growing
the allocator. -/
theorem st0S_transport
    (hr : ∀ j, j < 100 → j ≠ 11 → c'.nreg (sw j) = c.nreg (sw j))
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    SweepEv.St0S P c' H J := by
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d30, w30, d31, w31⟩ := h'
  obtain ⟨d30'⟩ := asm_modelDesc d30 w30 hm hA
  obtain ⟨d31'⟩ := asm_modelDesc d31 w31 hm hA
  grind [st0S_md]

end

/-! ## The outputs of stages 2/3 -/

/-- **The outputs of stages 2/3 survive** a step keeping their registers and the memory below the
allocator. -/
theorem out_transport
    (h : SweepEv.Out P J N₂ c)
    (hr : ∀ j, j = 200 ∨ j = 201 ∨ j = 300 ∨ j = 301 ∨ j = 302 → c'.nreg (sw j) = c.nreg (sw j))
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem)
    (hs : rd c bSweep 200 + 5 * rd c bSweep 201 ≤ c.nreg ALLOC)
    (hl : rd c bSweep 300 + 7 * rd c bSweep 301 ≤ c.nreg ALLOC)
    (ht : rd c bSweep 302 + 3 * (2 * N₂.nChords) ≤ c.nreg ALLOC) :
    SweepEv.Out P J N₂ c' := by
  have e : ∀ j, j = 200 ∨ j = 201 ∨ j = 300 ∨ j = 301 ∨ j = 302 → rd c' bSweep j = rd c bSweep j :=
    hr
  unfold SweepEv.Out at h ⊢
  rw [show rd c' bSweep 200 = rd c bSweep 200 from (by grind),
    show rd c' bSweep 201 = rd c bSweep 201 from (by grind),
    show rd c' bSweep 300 = rd c bSweep 300 from (by grind),
    show rd c' bSweep 301 = rd c bSweep 301 from (by grind),
    show rd c' bSweep 302 = rd c bSweep 302 from (by grind)]
  obtain ⟨rs, ls, hrl, hrs, hsok, hrw, hll, hls, hlok, hlw, htab⟩ := h
  refine ⟨rs, ls, hrl, fun i hi => ?_, hsok, hrw, hll, fun i hi => ?_, hlok, hlw, ?_, by grind⟩
  · rwd [hm, auto hm (rd c bSweep 200 + 5 * i + 1),
      auto hm (rd c bSweep 200 + 5 * i + 2), auto hm (rd c bSweep 200 + 5 * i + 3),
      auto hm (rd c bSweep 200 + 5 * i + 4)]
    exact hrs i hi
  · rwd [hm, auto hm (rd c bSweep 300 + 7 * i + 1),
      auto hm (rd c bSweep 300 + 7 * i + 2), auto hm (rd c bSweep 300 + 7 * i + 3),
      auto hm (rd c bSweep 300 + 7 * i + 4), auto hm (rd c bSweep 300 + 7 * i + 5),
      auto hm (rd c bSweep 300 + 7 * i + 6)]
    exact hls i hi
  all_goals grind [TabOK, tabOf]

/-! ## The environment of the answer phase -/

/-- **`AEnv` survives** a step keeping `sw j` for `j < 700` other than `sw 11` and the registers
`sw 620 … 659`, the memory below the allocator, and growing the allocator. -/
theorem aenv_transport {X : MemCtx} {Ok : Polygon → Model → Prop}
 (hX : X.CapLocal)
    (h : AEnv P W X Ok J H N₁ N₂ E c)
    (hr : ∀ j, j < 700 → j ≠ 11 → (j < 620 ∨ 660 ≤ j) → c'.nreg (sw j) = c.nreg (sw j))
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    AEnv P W X Ok J H N₁ N₂ E c' := by
  have r : ∀ j, j < 620 → j ≠ 11 → c'.nreg (sw j) = c.nreg (sw j) := by grind
  have e3 := auto r 3
  have e4 := auto r 4
  have e5 := auto r 5
  have e6 := auto r 6
  have e10 := auto r 10
  have eTB : c'.nreg TBR = c.nreg TBR := by grind
  have eTL : c'.nreg TLR = c.nreg TLR := by grind
  have hmE : sameBelow E c'.nmem c.nmem := fun a ha => hm a (by have := h.hE; omega)
  obtain ⟨b3, -⟩ := Restore.nf_bounds h.hN₁
  obtain ⟨b4, -⟩ := Restore.nf_bounds h.hN₂
  have hEA := h.hE
  refine
    { hG := h.hG
      hWh := h.hWh
      hX := ?_
      hcap := ?_
      hP := h.hP
      hOk₁ := h.hOk₁
      hOk₂ := h.hOk₂
      hN₁ := by rw [e3]; exact Robust.transport h.hN₁ hmE
      hN₂ := by rw [e4]; exact Robust.transport h.hN₂ hmE
      hNF₁ := h.hNF₁
      hNF₂ := h.hNF₂
      hdeg₁ := by rw [e6]; exact h.hdeg₁
      hdeg₂ := by rw [e6]; exact h.hdeg₂
      hsg₁ := by rw [e5]; exact h.hsg₁
      hsg₂ := by rw [e5]; exact h.hsg₂
      hst := auto st0S_transport h.hst
      hE := by omega
      hWm := h.hWm
      hK := ?_
      htab := ?_
      hbig₁ := by rw [eTL]; exact h.hbig₁
      hbig₂ := by rw [eTL]; exact h.hbig₂
      hbigE := ?_
      hTB := by rw [eTB]; exact h.hTB
      hTW := by rw [eTB, eTL]; have := h.hTW; omega
      hout := ?_
      hstops := ?_
      hlog := ?_
      htabw := ?_
      hK₁ := by rwd [e3, hm]; exact h.hK₁
      hK₂ := by rwd [e4, hm]; exact h.hK₂
      hmd₁ := fun j hj => by rw [auto r 30, auto r 20, hm _ ((show ∀ j, j < 5 → c.nreg (sw 30) + 1 + j < c.nreg ALLOC by
                                 intro j hj; have := h.hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1; omega) j hj), hm _ ((show ∀ j, j < 5 → c.nreg (sw 20) + j < c.nreg ALLOC by
                                 intro j hj; have := h.hst.2.2.2.2.2.2.2.1.1; omega) j hj)]; exact h.hmd₁ j hj
      hmd₂ := fun j hj => by rw [auto r 31, auto r 21, hm _ ((show ∀ j, j < 5 → c.nreg (sw 31) + 1 + j < c.nreg ALLOC by
                                 intro j hj; have := h.hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega) j hj), hm _ ((show ∀ j, j < 5 → c.nreg (sw 21) + j < c.nreg ALLOC by
                                 intro j hj; have := h.hst.2.2.2.2.2.2.2.2.2.1.1; omega) j hj)]; exact h.hmd₂ j hj }
  · rw [e10]; exact X.mono _ _ _ _ _ hA (auto X.local_ _ _ _ _ _ _ h.hX)
  · rw [e5, e10, hX _ _ _ _ _ hm h.hX]; exact h.hcap
  · obtain ⟨k0⟩ := h.hK
    grind [Consts]
  · intro j hj
    rw [eTL] at hj
    rw [eTB, hm _ (by have := h.hTW; omega)]
    exact h.htab j hj
  · rw [eTL, show rd c' bSweep 201 = rd c bSweep 201 from auto r 201,
      show rd c' bSweep 301 = rd c bSweep 301 from auto r 301]
    exact h.hbigE
  · exact auto out_transport h.hout _ hm h.hstops h.hlog h.htabw
  · rw [show rd c' bSweep 200 = rd c bSweep 200 from auto r 200,
      show rd c' bSweep 201 = rd c bSweep 201 from auto r 201]
    have := h.hstops; omega
  · rw [show rd c' bSweep 300 = rd c bSweep 300 from auto r 300,
      show rd c' bSweep 301 = rd c bSweep 301 from auto r 301]
    have := h.hlog; omega
  · rw [show rd c' bSweep 302 = rd c bSweep 302 from auto r 302]
    have := h.htabw; omega
