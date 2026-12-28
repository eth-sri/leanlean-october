module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvInit4
public import Chazelle.Core.SweepEvWinArcs

/-!
# The sweep (WP-D), stages 2–3: the initialisation, part 5 (the environment; task I)

From the precondition `Pre` the initialisation `initE` reaches a configuration `c₀` with the
environment `EvEnv` of the run steps, for every `H J N₁ N₂` of the precondition (`PreAt`):
`evEnv_of_init`.  **`initTask : InitTask`** (constant `κI = 40000`).

Transport lemmas: `modelDescAt_keep'` (both kinds of model descriptors), `st0S_keep` (the stage-0
state survives a step keeping `sw 0 … 99` and the memory below the allocator).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam

@[expose] public section

/-! ## Transport -/

variable {P : Polygon} {m m' F : ℕ → ℕ} {D E E' b0 b1 b2 W k : ℕ} {H : Host}
  {J J₀ : Merge.Junction} {c c' c₀ : Config}

/-- **A well-formed model descriptor** survives a change of the memory at or above its bound. -/
theorem modelDescAt_keep' {M : Model}
    (hwf : ModelDescWF P E m D) (hMD : ModelDescAt m D P.sheared M)
    (he : sameBelow E m' m) (hE : E ≤ E') :
    ModelDescAt m' D P.sheared M ∧ ModelDescWF P E' m' D := by
  rcases hMD with ⟨h0, H, C, hC, rfl⟩ | ⟨h1, hbit, rfl⟩
  · obtain ⟨w'⟩ := auto ShotList.modelDesc_keep
    grind [ModelDescAt]
  grind [ModelDescAt, ModelDescWF]

/-- Junction descriptors survive a change of the memory at or above the allocator. -/
theorem junction_keep
    (hJ : JunctionAt m b0 b1 b2 P.sheared H J) (hJW : JunctionWF P E m b0 b1 b2)
    (he : sameBelow E m' m) (hE : E ≤ E') :
    JunctionAt m' b0 b1 b2 P.sheared H J ∧ JunctionWF P E' m' b0 b1 b2 := by
  obtain ⟨l0, l1⟩ := chainDesc_keep hJW.1 hJ.1 he hE
  obtain ⟨r0, r1⟩ := chainDesc_keep hJW.2.1 hJ.2.1 he hE
  obtain ⟨w0, w1⟩ := chainDesc_keep hJW.2.2.1 hJ.2.2 he hE
  refine ⟨⟨l0, r0, w0⟩, l1, r1, w1, fun H' hH' => ?_⟩
  have := NFLoc.hostAt_unique w0.1 hH'
  subst this
  exact hJW.2.2.2 H hJ.2.2.1

/-- **The stage-0 state** survives a step keeping `sw 0 … 99` and the memory below the
allocator, and not lowering the allocator. -/
theorem st0S_keep
    (h : St0S P c H J) (hr : ∀ j, j < 100 → c'.nreg (sw j) = c.nreg (sw j))
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    St0S P c' H J := by
  obtain ⟨h90, h91, h92, h93, hJ, hJW, d20, w20, d21, w21, h23, h24, hR, hL, h33, h34, h35, md30,
    mw30, md31, mw31⟩ := h
  obtain ⟨hJ'⟩ := auto junction_keep
  obtain ⟨d20'⟩ := chainDesc_keep w20 d20 hm hA
  obtain ⟨d21'⟩ := chainDesc_keep w21 d21 hm hA
  obtain ⟨m30⟩ := modelDescAt_keep' mw30 md30 hm hA
  obtain ⟨m31⟩ := modelDescAt_keep' mw31 md31 hm hA
  refine ⟨by grind, by grind,
    by grind, by grind,
    by grind,
    by grind,
    by rwa [auto hr 20], by grind,
    by rwa [auto hr 21], by grind⟩

/-! ## Arithmetic -/

theorem clog_four_mul (x : ℕ) : Nat.clog 2 (4 * x) ≤ Nat.clog 2 x + 2 := by
  rwd [Nat.clog_le_iff_le_pow, pow_add]
  have := Nat.le_pow_clog (by norm_num : 1 < 2) x
  omega

theorem clog_le_self' (x : ℕ) : Nat.clog 2 x ≤ x := by
  rwd [Nat.clog_le_iff_le_pow]; exact Nat.lt_two_pow_self.le

/-! ## The environment -/

/-- The constant of the initialisation. -/
def κI : ℕ := 40000

attribute [grind =] κI

set_option maxRecDepth 20000 in
/-- **The environment after the initialisation.** -/
theorem evEnv_of_init {sh : Stmt} {Bs : Finset ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hXl : X.CapLocal) (hBs : Bs ⊆ oracleBands)
    (hsh : ShooterOK sh Bs F X Ok)
    (hpre : Pre X Ok P W c) (fr : Frame ioBands c c₀ k) (R : InitRes P J₀ c c₀)
    (hk : k ≤ 31100 + 6 * Nat.clog 2 (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1))
    (hroom : c.nreg ALLOC + κI * (c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + 1) ≤ W)
 {N₁ N₂ : NF} (hJ₀ : J = J₀)
    (hpa : PreAt X Ok P c H J N₁ N₂) : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂ := by
  subst hJ₀
  obtain ⟨hG, hWh, hX, hcap, -⟩ := hpre
  obtain ⟨hJ, hP, hOk1, hOk2, hNW1, hNW2, hNF1, hNF2, hdeg1, hdeg2, hsg1, hsg2, hst⟩ := hpa
  have hst' := hst
  obtain ⟨-, -, -, -, -, hJW, d20, w20, d21, w21, -⟩ := hst'
  have hm := R.mem
  have hA := fr.2.2.2.2.2.1
  have hAk := fr.2.2.2.2.2.2
  have kp : ∀ j, j < 600 → c₀.nreg (sw j) = c.nreg (sw j) := fun j hj =>
    auto R.keep _ (not_oracle_sw (by grind) (by grind))
  -- the normal forms
  have nN1 := hNW1.nfAt
  have nN2 := hNW2.nfAt
  have hK1 : c.nmem (rd c bSweep 3) = N₁.nChords := nN1.1
  have hK2 : c.nmem (rd c bSweep 4) = N₂.nChords := nN2.1
  have ha1 : c.nmem (c.nreg (sw 3) + 1) = N₁.arcs.length := nN1.2.1
  have ha2 : c.nmem (c.nreg (sw 4) + 1) = N₂.arcs.length := nN2.2.1
  have hA1 := arcsTask J.left P.sheared N₁ hP hNF1
  have hA2 := arcsTask J.right P.sheared N₂ hP hNF2
  rw [hK1, hK2] at hroom
  rw [ha1, ha2] at hk
  have hL := R.hTLR
  rw [ha1, ha2] at hL
  have hpow : N₁.arcs.length + N₂.arcs.length + 1 ≤ 2 ^ c₀.nreg TLR := by
    rw [hL]; exact auto Nat.le_pow_clog
  have hLle := clog_le_self' (N₁.arcs.length + N₂.arcs.length + 1)
  have hMD := R.hA
  have hTB := R.hTBR
  have hAl := R.hAl
  -- the descriptor of `C₁`
  obtain ⟨hmd, hmwf, hCD⟩ := auto modelDesc_of_copy (E' := c₀.nreg ALLOC) w20 d20 hMD hm R.md0
    (R.mdc)
  have ctx20 := chainCtx_of hG hWh hP hJ hJW d20 w20
  have ctx21 := chainCtx_of hG hWh hP hJ hJW d21 w21
  have ctxW := chainCtx_of (d := sw 2) hG hWh hP hJ hJW hJ.2.2 hJW.2.2.1
  have hWn := walk_two_le hJW.2.2.1 hJ.2.2 hWh
  have e10 := auto kp 10
  have e5 := auto kp 5
  have e6 := auto kp 6
  have e3 := auto kp 3
  have e4 := auto kp 4
  refine ⟨hsh, hBs, hXl, hG, hWh, hP, ?_, ?_, hOk1, hNF1, ?_, ?_, hNF2, ?_, hmd, hmwf, R.md0,
    R.hcd, ?_, ?_, ?_, R.hK, R.hO, R.hM, R.hgw, ?_, ?_, hWn, ?_, ?_, hOk2, ?_, ?_, ?_, R.htab,
    by omega, by omega, by omega, ?_, ?_, ?_, R.hTA⟩
  · rw [e10]; exact X.mono _ _ _ _ _ hA (auto X.local_ P c.nmem c₀.nmem)
  · rw [e10, e5]
    exact hcap.trans_eq (auto hXl P c.nmem c₀.nmem).symm
  · rwa [e5]
  · rw [e3]; exact (hNW1.transport hm).mono hA
  · rw [e4]; exact (hNW2.transport hm).mono hA
  · obtain ⟨g1, g2, -, ⟨H', -⟩, g5, g6⟩ := ctx20
    refine ⟨g1, g2, ?_, ⟨H, ?_, ?_⟩, g5, g6⟩
    · rw [R.hcd]; exact hmwf.2 R.md0
    · rwa [R.hcd]
    · exact hJW.2.2.2 H hJ.2.2.1
  · exact auto ctx21.transport
  · exact auto ctxW.transport
  · rw [R.hTA]
  · rw [R.hTA]; grind
  · refine ⟨H, ?_, auto st0S_keep⟩
    rwd [kp, kp, kp]
    exact (junction_keep hJ hJW hm hA).1
  · rwd [kp, kp, kp]
    exact (junction_keep hJ hJW hm hA).2
  · rwa [e5]
  · rwa [e6]
  · rwa [e6]
  · rw [e3]; exact (hNW1.transport hm).mono (by omega)
  · rw [e4]; exact (hNW2.transport hm).mono (by omega)
  · rw [hL]
    calc Nat.clog 2 (N₁.arcs.length + N₂.arcs.length + 1)
        ≤ Nat.clog 2 (4 * (N₁.nChords + N₂.nChords + 1)) :=
          auto Nat.clog_mono_right
      _ ≤ Nat.clog 2 (N₁.nChords + N₂.nChords + 1) + 2 := clog_four_mul _
      _ ≤ _ := by omega

/-! ## Task I -/

theorem InitRes.keep200
    (R : InitRes P J c c₀) : ∀ j, j < 200 → c₀.nreg (sw j) = c.nreg (sw j) := fun j hj => auto R.keep (sw j) (not_oracle_sw (by grind) (by grind))

set_option maxRecDepth 20000 in
/-- **Task I: the initialisation** (`initE`, constant `κI = 40000`). -/
theorem initTask : InitTask := by
  refine ⟨initE, κI, fun sh Bs F X Ok hXl hBs hsh P W c hw hpre hroom => ?_⟩
  have hpre' := hpre
  obtain ⟨hG, hWh, -, -, -, H₀, J₀, N₁₀, N₂₀, hJ₀, hP₀, -, -, hNW1, hNW2, hNF1, hNF2, -, -, -, -,
    hst⟩ := hpre'
  have nN1 := hNW1.nfAt
  have nN2 := hNW2.nfAt
  have hA1 := arcsTask J₀.left P.sheared N₁₀ hP₀ hNF1
  have hA2 := arcsTask J₀.right P.sheared N₂₀ hP₀ hNF2
  have hK1 : c.nmem (rd c bSweep 3) = N₁₀.nChords := nN1.1
  have hK2 : c.nmem (rd c bSweep 4) = N₂₀.nChords := nN2.1
  have ha1 : c.nmem (c.nreg (sw 3) + 1) = N₁₀.arcs.length := nN1.2.1
  have ha2 : c.nmem (c.nreg (sw 4) + 1) = N₂₀.arcs.length := nN2.2.1
  have h3 : c.nreg (sw 3) + 1 < c.nreg ALLOC := nfWithin_lt' hNW1
  have h4 : c.nreg (sw 4) + 1 < c.nreg ALLOC := nfWithin_lt' hNW2
  have hroom' := hroom
  rw [hK1, hK2] at hroom'
  unfold κI at hroom'
  obtain ⟨c₀, k, ex, hk, fr, R⟩ := auto initE_exec
  have hcl := clog_le_self' (N₁₀.arcs.length + N₂₀.arcs.length + 1)
  refine ⟨c₀, k, ex, by grind, fr, ex.wb_right, R.keep200, fun H J N₁ N₂ hpa => evEnv_of_init hXl hBs hsh hpre fr R hk hroom (junction_unique hpa.1 hJ₀) hpa⟩
