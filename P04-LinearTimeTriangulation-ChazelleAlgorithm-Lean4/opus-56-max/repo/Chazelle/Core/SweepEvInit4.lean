module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvInit3

/-!
# The sweep (WP-D), stages 2–3: the initialisation, part 4 (the whole program)

`initE = initRA ; symS ; md1S ; tabS ; cTB := ALLOC` and its run from the stage-0 state
(`initE_exec`, result `InitRes`): the constants (`Consts`, `MapK`, `OrgK`, `cGW`), the model
descriptor of `C₁` (`MD₁`, `CD₁`), the table of powers (`TBR`, `TLR`) and the table base
`cTB` (the final allocator); only the registers `sw 600 … 714`, the oracle bands and the allocator
change, the memory below the entry allocator is kept.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep

@[expose] public section

variable {m : ℕ → ℕ} {B E bw W d : ℕ} {P : Polygon} {H : Host} {C : Chain} {c : Config}
  {J : Merge.Junction}

set_option hygiene false in
/-- Register arithmetic on all named registers of the initialisation. -/
macro "swoInit4" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [iX, iN, iP, iA, iV, iE, iH, iY,
                iL, iT, iG, iO, iB, MD₁, CD₁, K0, K1, K2, K3, K4, K5, K6, ALLOC, TBR, TLR, cTB,
                cT1, sw] at *; omega))

/-- **The initialisation of `sweepEvSpec`'s program.** -/
def initE : Stmt :=
  initRA ;; symS ;; md1S ;; tabS ;; .instr (.copyN cTB ALLOC)

/-- The facts established by the initialisation. -/
structure InitRes (P : Polygon) (J : Merge.Junction) (c c₀ : Config) : Prop where
  keep : ∀ r, bandOf r ∉ oracleBands → r ≠ ALLOC → (r < sw 600 ∨ sw 715 ≤ r) →
    c₀.nreg r = c.nreg r
  mem : ∀ a, a < c.nreg ALLOC → c₀.nmem a = c.nmem a
  hA : c.nreg ALLOC ≤ c₀.nreg MD₁
  hK : Consts c₀
  hM : MapK J c₀
  hO : OrgK P J c₀
  hgw : c₀.nreg cGW = gW J
  md0 : c₀.nmem (c₀.nreg MD₁) = 0
  mdc : ∀ i, i < 5 → c₀.nmem (c₀.nreg MD₁ + 1 + i) = c.nmem (c.nreg (sw 20) + i)
  hcd : c₀.nreg CD₁ = c₀.nreg MD₁ + 1
  hTBR : c₀.nreg TBR = c₀.nreg MD₁ + 6
  hTLR : c₀.nreg TLR =
    Nat.clog 2 (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1)
  htab : ∀ j, j < c₀.nreg TLR → c₀.nmem (c₀.nreg TBR + j) = 2 ^ j
  hAl : c₀.nreg ALLOC = c₀.nreg TBR + c₀.nreg TLR
  hTA : c₀.nreg cTB = c₀.nreg ALLOC

/-- A normal form protected below `E` has its header below `E`. -/
theorem nfWithin_lt' {N : NF} (h : NFWithin m B E N) : B + 1 < E := by
  by_contra hc
  have := (auto h (upd m (B + 1) (N.arcs.length + 1))).2.1
  grind

section
variable (hwf : ChainWF P E m bw) (hC : ChainDescAt m bw P.sheared H C)
include hwf hC

/-- The number of edges of a chain with a well-formed descriptor. -/
theorem chain_m_le' : 2 * C.m + 2 ≤ 128 * P.n := by
  obtain ⟨hl, hHW, -⟩ := hwf.2 H C hC
  have h1 := C.add_one_le
  have h2 := auto NFLoc.chain_n_le
  omega

/-- The walk of `C` fits twice in the word bound. -/
theorem walk_two_le
    (hW : hostWords P.n ≤ W) :
    2 * C.model.W.n ≤ W := by
  have := chain_m_le' hwf hC
  rw [cm_n]; grind

end

/-- The chain context of a descriptor of a junction chain (host regular by `JunctionWF`). -/
theorem chainCtx_of
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hP : C.P.Simple)
    (hJ : JunctionAt c.nmem (c.nreg (sw 0)) (c.nreg (sw 1)) (c.nreg (sw 2)) P.sheared H J)
    (hJW : JunctionWF P (c.nreg ALLOC) c.nmem (c.nreg (sw 0)) (c.nreg (sw 1)) (c.nreg (sw 2)))
    (hd : ChainDescAt c.nmem (c.nreg d) P.sheared H C) (hw : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg d)) :
    ChainCtx P W c d C := by
  have := chain_m_le' hw hd
  unfold hostWords at hWh
  exact ⟨hG, by grind, hw, ⟨H, hd, hJW.2.2.2 H hJ.2.2.1⟩, hP, by omega⟩

set_option hygiene false

local macro "rw_kM" : tactic => `(tactic| (
    rw [kM' _ (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2),
      kS' _ (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2), keepA _ (by swoInit2)]))

set_option maxRecDepth 20000 in
/-- **The run of the initialisation** from the stage-0 state. -/
theorem initE_exec
    (hw : WordsBounded W c) (h0 : St0S P c H J) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hP : J.P.Simple) (h3 : c.nreg (sw 3) + 1 < c.nreg ALLOC)
    (h4 : c.nreg (sw 4) + 1 < c.nreg ALLOC)
    (hroom : c.nreg ALLOC + 31100 +
      2 * (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1) ≤ W) :
    ∃ c₀ k, Exec P W initE c c₀ k ∧
      k ≤ 31100 + 6 * Nat.clog 2 (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1) ∧
      Frame ioBands c c₀ k ∧ InitRes P J c c₀ := by
  set_a₁
  have h0' := h0
  obtain ⟨-, -, -, -, hJ, hJW, d20, w20, -⟩ := h0'
  have hWn := walk_two_le hJW.2.2.1 hJ.2.2 hWh
  -- part A
  obtain ⟨c₁, kA, eA, hkA, mA, rrA, rmA, oA, keepA, KA, MA, gwA, o2m, om, otop, oS, o2m6⟩ :=
    auto initRA_exec
  have_hA₁
  obtain ⟨c₂, kS, eS, hkS, fS, ⟨s, hs, hsl, hse⟩, keepS⟩ :=
    auto symS_exec eA.wb_right (show ChainCtx P W c₁ (sw 20) J.left by grind [chainCtx_of, Merge.Junction.left])
  have hA₂ := fS.2.2.2.2.2.2
  have hA₂' := fS.2.2.2.2.2.1
  have kS' : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → (r < sw 645 ∨ sw 647 < r) →
      (r < sw 705 ∨ sw 709 < r) := fun r h1 h2 h3 h4 =>
    auto keepS r (not_oracle_sw h1 h2)
  -- the model descriptor
  have KS : Consts c₂ := by
    obtain ⟨a⟩ := KA
    grind [Consts]
  have k20' : c₂.nreg (sw 20) = c.nreg (sw 20) := by
    grind
  obtain ⟨c₃, kM, eM, hkM, aM, mdM, cdM, m0M, mcM, mlM, keepM, rrM, rmM, oM⟩ :=
    auto md1S_exec (P := P) eS.wb_right KS (by rw [k20']; have := w20.1; omega)
  have fM : Frame ioBands c₂ c₃ kM := ⟨fun r hb hr => by
      refine keepM r hr ?_ ?_ ?_ ?_ <;> rintro rfl <;> exact hb (sw_io (by swoInit2) (by swoInit2)),
    by grind, mlM, by grind, oM, by grind⟩
  -- the table
  have kM' : agreesOn r c₃ c₂, 240000 ≤ r → r < 250000 → r ≠ MD₁ → r ≠ CD₁ → r ≠ iA → r ≠ iV := by grind
  have s3 : c₃.nreg (sw 3) = c.nreg (sw 3) := by
    rw_kM
  have s4 : c₃.nreg (sw 4) = c.nreg (sw 4) := by
    rw_kM
  have mem₃ : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem := fun a ha => by
    rwd [mlM, fS.2.2.1, mA]
  have ea₁ : c₃.nmem (c₃.nreg (sw 3) + 1) = a₁ := by grind
  have ea₂ : c₃.nmem (c₃.nreg (sw 4) + 1) = a₂ := by grind
  obtain ⟨c₄, kT, eT, hkT, tB, tL, tA, ttab, tmem, keepT, rrT, rmT, oT⟩ :=
    auto tabS_exec (P := P) eM.wb_right (by rw [kM' _ (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2)]; exact KS.2.1)
  rw [ea₁, ea₂] at hkT tL
  have fT : Frame ioBands c₃ c₄ kT := ⟨fun r hr hrA => by
      refine keepT r hrA ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro rfl <;>
        exact hr (sw_io (by swoInit4) (by swoInit4)),
    by grind, tmem, by grind, oT, by grind⟩
  -- the table base
  have eC := Exec.copyN (P := P) eT.wb_right cTB ALLOC
  set c₅ := { c₄ with nreg := upd c₄.nreg cTB (c₄.nreg ALLOC) } with hc₅
  have k5 : keeps c₅ c₄ [cTB] := fun r h => by
    simp only [hc₅]; rw [auto upd_other]
  -- registers kept from part `A` on
  have keepR : agreesOn r c₅ c₁, bandOf r ∉ oracleBands → r ≠ ALLOC → (r < sw 645 ∨ sw 647 < r) →
      (r < sw 700 ∨ sw 715 ≤ r) → r ≠ MD₁ → r ≠ CD₁ → r ≠ TBR → r ≠ TLR → r ≠ cTB := fun r ho hA h1 h2 a b d e f => by
    rw [k5 r f, keepT r hA d e (by rintro rfl; swoInit4) (by rintro rfl; swoInit4) (by rintro rfl; swoInit4)
      (by rintro rfl; swoInit4) (by rintro rfl; swoInit4), keepM r hA a b (by rintro rfl; swoInit2)
      (by rintro rfl; swoInit2), keepS r ho hA h1 (by swoInit2)]
  have kc : ∀ i, 610 ≤ i → i ≤ 660 → (i < 645 ∨ 647 < i) → i ≠ 650 → i ≠ 651 →
      c₅.nreg (sw i) = c₁.nreg (sw i) := fun i h1 h2 h3 h4 h5 =>
    keepR _ (not_oracle_sw (by swoInit2) (by swoInit2)) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2)
      (by swoInit2) (by swoInit2) (by swoInit2)
  refine ⟨c₅, kA + (kS + (kM + (kT + 1))), eA ;; eS ;; eM ;; eT ;; eC, ?_,
    frame_ioB ((auto frame_regs kA _ rrA mA rmA oA).trans (frame_ioB (fS.trans (frame_ioB (fM.trans (frame_ioB (fT.trans (frame_regs 1 (fun r hr => by
      simp only [hc₅]; rw [upd_other _ _ _ (by rintro rfl; exact hr (sw_io (by swoInit2) (by swoInit2)))])
      rfl rfl rfl rfl)))))))),
    ⟨fun r ho hA hr => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · omega
  · rw [keepR r ho hA (by swoInit2) (by swoInit2) (by rintro rfl; swoInit2) (by rintro rfl; swoInit2)
      (by rintro rfl; swoInit2) (by rintro rfl; swoInit2) (by rintro rfl; swoInit2)]
    grind
  · rwd [tmem, mem₃ a ha]
  · rw [k5 MD₁ (by swoInit2), keepT MD₁ (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
      (by swoInit4) (by swoInit4), mdM]; omega
  · obtain ⟨a, b, d, e, f, g, i⟩ := KA
    exact ⟨(auto kc 610).trans a,
      (auto kc 611).trans b,
      (auto kc 612).trans d,
      (auto kc 613).trans e,
      (auto kc 614).trans f,
      (auto kc 615).trans g,
      (auto kc 616).trans i⟩
  · obtain ⟨a, b, d, e, f, g, i, j⟩ := MA
    exact ⟨(auto kc 652).trans a,
      (auto kc 653).trans b,
      (auto kc 654).trans d,
      (auto kc 655).trans e,
      (auto kc 656).trans f,
      (auto kc 657).trans g,
      (auto kc 658).trans i,
      (auto kc 660).trans j⟩
  · refine ⟨(auto kc 640).trans o2m,
      (auto kc 641).trans om,
      (auto kc 642).trans otop,
      (auto kc 643).trans oS,
      (auto kc 644).trans o2m6,
      s, ?_, hsl, hse⟩
    have t : ∀ i, 645 ≤ i → i ≤ 647 → c₅.nreg (sw i) = c₂.nreg (sw i) := fun i h1 h2 => by
      rw [k5 (sw i) (by swoInit2), keepT (sw i) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
        (by swoInit4) (by swoInit4) (by swoInit4), keepM (sw i) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2) (by swoInit2)]
    exact symPtIn_transport hs (auto t 645)
      (auto t 646) (auto t 647)
  · exact (auto kc 659).trans gwA
  · rwd [k5 MD₁ (by swoInit2), keepT MD₁ (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
      (by swoInit4) (by swoInit4), mdM, tmem, m0M]
  · intro i hi
    rwd [k5 MD₁ (by swoInit2), keepT MD₁ (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
      (by swoInit4) (by swoInit4), mdM, tmem, mcM i hi, k20', fS.2.2.1 _ (by
        have := w20.1; omega), mA]
  · rw [k5 CD₁ (by swoInit2), k5 MD₁ (by swoInit2), keepT CD₁ (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
      (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4), keepT MD₁ (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
      (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4), mdM, cdM]
  · rw [k5 TBR (by swoInit2), k5 MD₁ (by swoInit2), keepT MD₁ (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4)
      (by swoInit4) (by swoInit4) (by swoInit4) (by swoInit4), tB, aM, mdM]
  · rw [k5 TLR (by swoInit2), tL]
  · intro j hj
    rw [k5 TLR (by swoInit2)] at hj
    rw [k5 TBR (by swoInit2), tB]
    exact ttab j hj
  · rw [k5 ALLOC (by swoInit2), k5 TBR (by swoInit2), k5 TLR (by swoInit2), tA, tB]
  · simp only [hc₅]; rw [upd_same, upd_other _ _ _ (by swoInit2)]
