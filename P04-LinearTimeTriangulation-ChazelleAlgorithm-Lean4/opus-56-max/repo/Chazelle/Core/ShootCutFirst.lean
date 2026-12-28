module

public import Chazelle.Auto
public import Chazelle.Core.ShootCutGen

/-!
# WP-G, part 29: the first piece

* `uFlag_exec`: the flag of the uncounted block and the position in it;
* the pieces `pSE`, `pSV`, `pVE` (kind `0`) and their weights (`wt_last_edge`: from the last
  edge `2m + 5` of the double boundary into the uncounted block, at most `1`);
* `first_exec`: the first piece, from the start `s` to the first walk vertex `c₀` of the main
  loop, or, when the subarc is short (`Done`), to its end `e`.
-/

namespace Chazelle.Core.ShootCut

open Machine Programs SignK

@[expose] public section

variable {W p m n v A₀ K tgt : ℕ} {x y s e : WPos} {emit B : Stmt}

/-- **The flag of the uncounted block** of the walk edge in `src`, and its position there. -/
theorem uFlag_exec {P : Polygon} (d : Config) (hw : WordsBounded W d) (src dst idx : ℕ)
    (h1 : src ≠ dst) (h2 : dst ≠ idx) (h3 : dst ≠ 150091) (hs : d.nreg src = p)
    (hp : p < 2 * m + 7) (h96 : d.nreg 150096 = 6) (h91 : d.nreg 150091 = 1)
    (h32 : d.nreg 150032 = 2 * m + 6) (hW : 7 ≤ W) :
    runs P W (uFlag src dst idx) d 8 d',
      d'.nreg dst = (if p ≤ 5 ∨ p = 2 * m + 6 then 1 else 0) ∧ d'.nreg idx = uIx p ∧
      keeps d' d [dst, idx] ∧ d'.nmem = d.nmem := by
  unfold uFlag uIx
  by_cases hp6 : p < 6
  · refine spec_ifLtN_true (by omega) ?_
    refine spec_step (auto Exec.constN) fun w₁ => ?_
    refine spec_step (auto Exec.addN)
      fun w₂ => auto spec_nil
    all_goals grind
  · by_cases hpm : p < 2 * m + 6
    · refine spec_ifLtN_false (by omega)
        (spec_ifLtN_true (by omega) ?_)
      refine spec_step (auto Exec.constN) fun w₁ => ?_
      refine spec_step (auto Exec.constN)
        fun w₂ => auto spec_nil
      all_goals grind
    · refine spec_ifLtN_false (by omega)
        (spec_ifLtN_false (by omega)
          (spec_ifLtN_false (by omega) ?_))
      refine spec_step (auto Exec.constN) fun w₁ => ?_
      refine spec_step (auto Exec.constN)
        fun w₂ => auto spec_nil
      all_goals grind

/-! ## The pieces of kind `0` -/

/-- The piece `[s, e]`. -/
def pSE (s e : WPos) : Pc := ⟨s, e, 0, 0, 0, 0, 0⟩

/-- The piece from `s` to the walk vertex `v`. -/
def pSV (s : WPos) (v : ℕ) : Pc := ⟨s, ⟨v, 0⟩, 0, 0, 0, 0, 0⟩

/-- The piece from the walk vertex `v` to `e`. -/
def pVE (v : ℕ) (e : WPos) : Pc := ⟨⟨v, 0⟩, e, 0, 0, 0, 0, 0⟩

/-- **From the last edge of the double boundary into the uncounted block**: weight at most
`1`. -/
theorem wt_last_edge (C : Chain) (Q : Polygon)
    (hx : C.model.ProperPos Q n x) (hy : C.model.ProperPos Q n y)
    (hxe : x.edge = 2 * C.m + 5) (hU : InU C y.edge) :
    C.model.arcWt (C.model.key Q x) (C.model.key Q y) ≤ 1 := by
  rw [arcWt_chain C Q hx hy]
  have hc' := keyCeil_le y.edge (C.model.param Q y)
  unfold arcWtNat

  rw [hxe]
  split_ifs with h
  · omega
  · rcases hU with hU | hU
    · omega
    · exfalso
      apply h
      rw [hU]
      push_cast
      linarith [hx.2.1, hy.1]

variable {P : Polygon} {C : Chain} {m₀ : ℕ → ℕ} {h γ : ℕ}

section
variable (hs : C.model.ProperPos P.sheared P.n s)
include hs

theorem pSE_ok
    (he : C.model.ProperPos P.sheared P.n e) (hs1 : s.edge < 2 * C.m + 7)
    (he1 : e.edge < 2 * C.m + 7)
    (hw : C.model.arcWt (C.model.key P.sheared s) (C.model.key P.sheared e) ≤ 1) :
    PcOK P C m₀ h γ (pSE s e) :=
  ⟨hs, he, hs1, he1, Or.inl rfl, fun _ => hw, fun h1 => by simp [pSE] at h1⟩

theorem pSV_ok
    (hs1 : s.edge < 2 * C.m + 7) (hv : v < 2 * C.m + 7)
    (hw : C.model.arcWt (C.model.key P.sheared s) v ≤ 1) :
    PcOK P C m₀ h γ (pSV s v) :=
  ⟨hs, proper_vtx' P C v, hs1, hv, Or.inl rfl, fun _ => by simp only [pSV, key_hgt0]; omega,
    fun h1 => by simp [pSV] at h1⟩

end

theorem pVE_ok (he : C.model.ProperPos P.sheared P.n e)
    (he1 : e.edge < 2 * C.m + 7) (hv : v < 2 * C.m + 7)
    (hw : C.model.arcWt v (C.model.key P.sheared e) ≤ 1) :
    PcOK P C m₀ h γ (pVE v e) :=
  ⟨proper_vtx' P C v, he, hv, he1, Or.inl rfl, fun _ => by simp only [pVE, key_hgt0]; omega,
    fun h1 => by simp [pVE] at h1⟩

/-- **A leaf**: a piece written by the block `B`, handed to `emit`, then one instruction `T`
(writing the register `tgt` of the core). -/
theorem leaf_exec {Pv : Pc → Prop} {I : List Pc → Config → Prop}
    (hE : EmitOK P W emit A₀ Pv I K) {ps : List Pc} {pc : Pc} {T : Instr}
 {post : Config → Prop} (d : Config) (hI : I ps d) (hpv : Pv pc)
    (hB : runs P W B d 5 d₁, PcRegs d₁ pc ∧ FrameB Scr d d₁ ∧
      (agreesOn r d₁ d, Keep r))
    (hT : ∀ d₂ : Config, WordsBounded W d₂ → (agreesOn r d₂ d, Keep r) →
      ∃ d₃, Exec P W (.instr T) d₂ d₃ 1 ∧ FrameB Scr d₂ d₃ ∧ post d₃ ∧
        keeps d₃ d₂ [tgt] ∧ d₃.nmem = d₂.nmem) :
    runs P W (B ;; emit ;; .instr T) d (K + 6) d',
      I (ps ++ [pc]) d' ∧ post d' ∧ (agreesOn r d' d, Keep r → r ≠ tgt) ∧
      (sameBelow A₀ d'.nmem d.nmem) := by
  obtain ⟨d₁, k₁, e₁, hk₁, hR, fr₁, kp₁⟩ := hB
  obtain ⟨d₂, k₂, e₂, hk₂, hI₂, kp₂, mem₂⟩ := hE.run _ pc d₁ e₁.wb_right (auto hE.stable) hR hpv
  obtain ⟨d₃, e₃, fr₃, hp₃, r₃, m₃⟩ := auto hT d₂ e₂.wb_right
  refine ⟨d₃, k₁ + (k₂ + 1), e₁ ;; e₂ ;; e₃, by omega, auto hE.stable, hp₃,
    by grind, fun a ha => ?_⟩
  rw [m₃, mem₂ a ha, fr₁.2.2.1]

section
variable (d : Config) (hw : WordsBounded W d) (h01 : d.nreg 150001 = s.edge)
  (h02 : d.nreg 150002 = s.hgt)
include hw h01 h02

theorem pcSE_exec
    (h03 : d.nreg 150003 = e.edge)
    (h04 : d.nreg 150004 = e.hgt) :
    runs P W pcSE d 5 d₁, PcRegs d₁ (pSE s e) ∧ FrameB Scr d d₁ ∧
      (agreesOn r d₁ d, Keep r) := by
  obtain ⟨d₁, k₁, e₁, hk₁, v50, v51, v52, v53, v54, r₁⟩ : runsEq P W pcSE d 5 d₁,
    d₁.nreg 150050 = s.edge ∧ d₁.nreg 150051 = s.hgt ∧ d₁.nreg 150052 = e.edge ∧
      d₁.nreg 150053 = e.hgt ∧ d₁.nreg 150054 = 0 ∧
      (agreesOn r d₁ d, (r < 150050 ∨ 150055 ≤ r)) := by
    exec_block
    all_goals grind
  exact ⟨d₁, k₁, e₁, by omega, ⟨v50, v51, v52, v53, v54, fun h => by grind [pSE]⟩,
    auto exec_frameB, by grind⟩

theorem pcSV_exec
    (h75 : d.nreg 150075 = v) :
    runs P W pcSV d 5 d₁, PcRegs d₁ (pSV s v) ∧ FrameB Scr d d₁ ∧
      (agreesOn r d₁ d, Keep r) := by
  obtain ⟨d₁, k₁, e₁, hk₁, v50, v51, v52, v53, v54, r₁⟩ : runsEq P W pcSV d 5 d₁,
    d₁.nreg 150050 = s.edge ∧ d₁.nreg 150051 = s.hgt ∧ d₁.nreg 150052 = v ∧
      d₁.nreg 150053 = 0 ∧ d₁.nreg 150054 = 0 ∧
      (agreesOn r d₁ d, (r < 150050 ∨ 150055 ≤ r)) := by
    exec_block
    all_goals grind
  exact ⟨d₁, k₁, e₁, by omega, ⟨v50, v51, v52, v53, v54, fun h => by grind [pSV]⟩,
    auto exec_frameB, by grind⟩

end

theorem pcVE_exec (d : Config) (hw : WordsBounded W d) (hW : 1 ≤ W)
    (h75 : d.nreg 150075 = v) (h03 : d.nreg 150003 = e.edge) (h04 : d.nreg 150004 = e.hgt) :
    runs P W pcVE d 5 d₁, PcRegs d₁ (pVE v e) ∧ FrameB Scr d d₁ ∧
      (agreesOn r d₁ d, Keep r) := by
  obtain ⟨d₁, k₁, e₁, hk₁, v50, v51, v52, v53, v54, r₁⟩ : runsEq P W pcVE d 5 d₁,
    d₁.nreg 150050 = v ∧ d₁.nreg 150051 = 0 ∧ d₁.nreg 150052 = e.edge ∧
      d₁.nreg 150053 = e.hgt ∧ d₁.nreg 150054 = 0 ∧
      (agreesOn r d₁ d, (r < 150050 ∨ 150055 ≤ r)) := by
    exec_block
    all_goals grind
  exact ⟨d₁, k₁, e₁, by omega, ⟨v50, v51, v52, v53, v54, fun h => by grind [pVE]⟩,
    auto exec_frameB, by grind⟩
