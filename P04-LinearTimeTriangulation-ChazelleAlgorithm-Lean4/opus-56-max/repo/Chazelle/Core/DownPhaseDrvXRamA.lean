module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXRamDef

/-!
# Down phase, extraction (D6), RAM part 1: height order, walk indices, key order

Executions of `hltS`, `ivBS`, `succS`, `qES`, `posLtS` (their outputs as functions of their
inputs, write sets, cost bounds).
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK

@[expose] public section

variable {src dst n : ℕ} {li : Bool}

open Classical in
/-- The value computed by `hltS`. -/
noncomputable def hltF (P : Polygon) (u v : ℕ) : ℕ :=
  if Mountain.ylexLT (P.vtx u) (P.vtx v) then 1 else 0

/-- The registers `hltS` writes. -/
def Bhlt (r : ℕ) : Bool := decide (r = 217160 ∨ r = 217161 ∨ r = 217162)

attribute [grind =] Bhlt

theorem wr_hlt : wr Bhlt hltS = true := by decide

section exec

variable {P : Polygon} {W : ℕ}

/-- **`hltS`**: the height order of the input vertices. -/
theorem hltS_exec (d : Config) (hw : WordsBounded W d) (hW : 1 ≤ W) :
    runs P W hltS d 12 d',
      d'.nreg 217162 = hltF P (d.nreg 217160) (d.nreg 217161) ∧ FrameB Bhlt d d' := by
  obtain ⟨d', k, ex, hk, h1⟩ : runs P W hltS d 12 d',
    d'.nreg 217162 = hltF P (d.nreg 217160) (d.nreg 217161) := by
    unfold hltS hltF
    refine spec_seq ?_
    exec_block
    by_cases hy : (P.vtx (d.nreg 217160)).2 < (P.vtx (d.nreg 217161)).2
    · refine_spec_ifLtR_true
      all_goals grind [Mountain.ylexLT]
    · refine spec_ifLtR_false (by grind) ?_
      by_cases hy' : (P.vtx (d.nreg 217161)).2 < (P.vtx (d.nreg 217160)).2
      · refine_spec_ifLtR_true
        all_goals grind [Mountain.ylexLT]
      · refine spec_ifLtR_false (by grind) ?_
        refine spec_seq ?_
        exec_block
        by_cases hx : (P.vtx (d.nreg 217160)).1 < (P.vtx (d.nreg 217161)).1
        · refine_spec_ifLtR_true
          all_goals grind [Mountain.ylexLT]
        · refine spec_ifLtR_false (by grind) ?_
          exec_block
          all_goals grind [Mountain.ylexLT]
  exact ⟨d', k, ex, hk, h1, exec_frameB ex wr_hlt⟩

/-- The register value of the `li` bit. -/
def liV (li : Bool) : ℕ := if li then 1 else 0

theorem liV_le (li : Bool) : liV li ≤ 1 := by grind [liV]

section
variable (d : Config) (hw : WordsBounded W d) (h20 : d.nreg 217020 = n)
include hw h20

/-- **`ivBS`**: `dst := ivB li n src`. -/
theorem ivBS_exec
    (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (hsd : src ≠ dst) (_hd20 : dst ≠ 217020) (_hd27 : dst ≠ 217027) :
    runs P W (ivBS src dst) d 4 d',
      d'.nreg = upd d.nreg dst (DrvR.ivB li n (d.nreg src)) ∧ d'.rreg = d.rreg ∧
      d'.nmem = d.nmem ∧ d'.rmem = d.rmem ∧ d'.output = d.output := by
  unfold ivBS
  cases li
  · refine spec_ifLtN_true (by grind [liV]) ?_
    refine spec_step (auto Machine.Exec.subN) fun hw₁ => ?_
    refine spec_step (auto Machine.Exec.subN) fun hw₂ => ?_
    refine spec_nil hw₂ ⟨by omega, ?_, rfl, rfl, rfl, rfl⟩
    grind [DrvR.ivB]
  · refine spec_ifLtN_false (by grind [liV]) ?_
    refine spec_step (auto Machine.Exec.copyN) fun hw₁ => ?_
    refine spec_nil hw₁ ⟨by omega, ?_, rfl, rfl, rfl, rfl⟩
    simp [DrvR.ivB]

/-- **`succS`**: `dst := (src + 1) mod n` for `src < n`. -/
theorem succS_exec
    (h27 : d.nreg 217027 = 1) (hs : d.nreg src < n) (hnW : n ≤ W)
    (hd20 : dst ≠ 217020) :
    runs P W (succS src dst) d 4 d',
      d'.nreg = upd d.nreg dst ((d.nreg src + 1) % n) ∧ d'.rreg = d.rreg ∧
      d'.nmem = d.nmem ∧ d'.rmem = d.rmem ∧ d'.output = d.output := by
  refine spec_seq ?_
  refine spec_step (auto Machine.Exec.addN) fun hw₁ => ?_
  refine spec_nil hw₁ ?_
  by_cases h : d.nreg src + 1 < n
  · refine spec_ifLtN_true (by grind) ?_
    refine spec_skip hw₁ ⟨by omega, ?_, rfl, rfl, rfl, rfl⟩
    rw [h27, Nat.mod_eq_of_lt h]
  · refine spec_ifLtN_false (by grind) ?_
    refine spec_step (auto Machine.Exec.constN) fun hw₂ => ?_
    refine spec_nil hw₂ ⟨by omega, ?_, rfl, rfl, rfl, rfl⟩
    simp only [Machine.upd_upd_same, h27]
    rw [show d.nreg src + 1 = n by omega, Nat.mod_self]

/-- **`qES`**: `dst := qE li n src` (scratch `217104`). -/
theorem qES_exec
    (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (hs : d.nreg src < n) (hnW : n ≤ W) (hsd : src ≠ dst) (_hd20 : dst ≠ 217020)
    (hd27 : dst ≠ 217027) (_hd04 : dst ≠ 217104) (hs04 : src ≠ 217104) :
    runs P W (qES src dst) d 8 d', d'.nreg dst = DrvR.qE li n (d.nreg src) ∧
      keeps d' d [dst, 217104] ∧ d'.rreg = d.rreg ∧
      d'.nmem = d.nmem ∧ d'.rmem = d.rmem ∧ d'.output = d.output := by
  unfold qES
  cases li
  · refine spec_ifLtN_true (by grind [liV]) ?_
    refine spec_seq ?_
    refine spec_step (auto Machine.Exec.addN) fun hw₁ => ?_
    refine spec_nil hw₁ ?_
    set f := upd d.nreg 217104 (d.nreg src + d.nreg 217027) with hf
    have g : ∀ r, r ≠ 217104 → f r = d.nreg r := by grind
    have g04 : f 217104 = d.nreg src + 1 := by grind
    have g20 : f 217020 = n := by grind
    by_cases h : d.nreg src + 1 < n
    · refine spec_ifLtN_true (by grind) ?_
      refine spec_step (auto Machine.Exec.subN) fun hw₂ => ?_
      refine spec_step (auto Machine.Exec.subN) fun hw₃ => ?_
      refine spec_step (auto Machine.Exec.subN) fun hw₄ => ?_
      refine spec_nil hw₄ ⟨by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
      all_goals grind [DrvR.qE]
    · refine spec_ifLtN_false (by grind) ?_
      refine spec_step (auto Machine.Exec.subN) fun hw₂ => ?_
      refine spec_nil hw₂ ⟨by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
      all_goals grind [DrvR.qE]
  · refine spec_ifLtN_false (by grind [liV]) ?_
    refine spec_step (auto Machine.Exec.copyN) fun hw₁ => ?_
    refine spec_nil hw₁ ⟨by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
    all_goals grind [DrvR.qE]

end

open Classical in
/-- The value computed by `posLtS`. -/
noncomputable def posLtF (P : Polygon) (li : Bool) (n ae ah be bh : ℕ) : ℕ :=
  if ae < be then 1 else if be < ae then 0 else if ah = bh then 0 else
    if hltF P (DrvR.ivB li n ae) (DrvR.ivB li n ((ae + 1) % n)) = hltF P (ah - 1) (bh - 1) then 1
    else 0

/-- The registers `posLtS` writes. -/
def BposLt (r : ℕ) : Bool :=
  decide (r = 217154 ∨ r = 217155 ∨ r = 217156 ∨ r = 217160 ∨ r = 217161 ∨ r = 217162)

attribute [grind =] BposLt

theorem wr_posLt : wr BposLt posLtS = true := by decide

section
variable (d : Config) (hw : WordsBounded W d) (h20 : d.nreg 217020 = n)
  (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1) (hae : d.nreg 217150 < n) (hnW : n ≤ W)
  (hW : 1 ≤ W)
include hw h20 h26 h27 hae hnW hW

/-- The core of `posLtS`. -/
theorem posLtCore_exec :
    runs P W posLtCore d 45 d', d'.nreg 217154 = (if hltF P (DrvR.ivB li n (d.nreg 217150))
        (DrvR.ivB li n ((d.nreg 217150 + 1) % n)) = hltF P (d.nreg 217151 - 1) (d.nreg 217153 - 1)
        then 1 else 0) := by
  -- `u1 := ivB ae`
  obtain ⟨d1, k1, e1, hk1, n1, -⟩ := auto ivBS_exec (P := P) d hw (src := 217150)
    (dst := 217160)
  have v1 : keeps d1 d [217160] := fun r hr => by rw [n1, auto Machine.upd_other]
  -- `q1 := (ae + 1) mod n`
  obtain ⟨d2, k2, e2, hk2, n2, -⟩ := auto succS_exec (P := P) d1 e1.wb_right (src := 217150)
    (dst := 217155) _ _
    _ hnW
  have v2 : keeps d2 d1 [217155] := fun r hr => by rw [n2, auto Machine.upd_other]
  -- `u2 := ivB q1`
  obtain ⟨d3, k3, e3, hk3, n3, -⟩ := auto ivBS_exec (P := P) d2 e2.wb_right (src := 217155)
    (dst := 217161) (by rwd [v2, v1, h20])
    (by rwd [v2, v1, h26])
  have v3 : keeps d3 d2 [217161] := fun r hr => by rw [n3, auto Machine.upd_other]
  have a160 : d3.nreg 217160 = DrvR.ivB li n (d.nreg 217150) := by
    rwd [v3, v2, n1, Machine.upd_same]
  have a161 : d3.nreg 217161 = DrvR.ivB li n ((d.nreg 217150 + 1) % n) := by
    rwd [n3, Machine.upd_same, n2, Machine.upd_same, v1]
  -- `up`
  obtain ⟨d4, k4, e4, hk4, up4, f4⟩ := hltS_exec (P := P) d3 e3.wb_right hW
  have v4 := f4.1
  have g4 : agreesOn r d4 d, Bhlt r = false → r ≠ 217155 := by grind
  -- heights
  obtain ⟨d5, k5, e5, hk5, a56, a60, a61, g5⟩ : runsEq P W (block [.copyN 217156 217162,
      .subN 217160 217151 217027, .subN 217161 217153 217027]) d4 3 d5,
    d5.nreg 217156 = d4.nreg 217162 ∧ d5.nreg 217160 = d.nreg 217151 - 1 ∧
      d5.nreg 217161 = d.nreg 217153 - 1 ∧
      keeps d5 d4 [217156, 217160, 217161] := by
    have hw4 := e4.wb_right
    exec_block
    grind
  -- `hc`
  obtain ⟨d6, k6, e6, hk6, hc6, f6⟩ := hltS_exec (P := P) d5 e5.wb_right hW
  have b56 : d6.nreg 217156 = hltF P (DrvR.ivB li n (d.nreg 217150))
      (DrvR.ivB li n ((d.nreg 217150 + 1) % n)) := by
    grind
  rw [a60, a61] at hc6
  -- the comparison
  obtain ⟨d7, k7, e7, hk7⟩ : runs P W (.ifLtN 217156 217162 (block [.constN 217154 0])
      (.ifLtN 217162 217156 (block [.constN 217154 0]) (block [.constN 217154 1]))) d6 5 d7,
    d7.nreg 217154 = (if d6.nreg 217156 = d6.nreg 217162 then 1 else 0) := by
    have hw6 := e6.wb_right
    by_cases c1 : d6.nreg 217156 < d6.nreg 217162
    · refine spec_ifLtN_true c1 ?_
      exec_block
      all_goals grind
    · refine spec_ifLtN_false c1 ?_
      by_cases c2 : d6.nreg 217162 < d6.nreg 217156
      · refine spec_ifLtN_true c2 ?_
        exec_block
        all_goals grind
      · refine spec_ifLtN_false c2 ?_
        exec_block
        all_goals grind
  refine ⟨d7, k1 + (k2 + (k3 + (k4 + (k5 + (k6 + k7))))),
    e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; e7, by omega, ?_⟩
  grind

/-- **`posLtS`**: the key order of two interior positions. -/
theorem posLtS_exec :
    runs P W posLtS d 52 d',
      d'.nreg 217154 = posLtF P li n (d.nreg 217150) (d.nreg 217151) (d.nreg 217152)
        (d.nreg 217153) ∧ FrameB BposLt d d' := by
  obtain ⟨d', k, ex, hk, hv⟩ : runs P W posLtS d 52 d',
    d'.nreg 217154 = posLtF P li n (d.nreg 217150) (d.nreg 217151) (d.nreg 217152)
        (d.nreg 217153) := by
    unfold posLtS posLtF
    by_cases c1 : d.nreg 217150 < d.nreg 217152
    · refine spec_ifLtN_true c1 ?_
      exec_block
      all_goals grind
    · refine spec_ifLtN_false c1 ?_
      by_cases c2 : d.nreg 217152 < d.nreg 217150
      · refine spec_ifLtN_true c2 ?_
        exec_block
        all_goals grind
      · refine spec_ifLtN_false c2 ?_
        by_cases c3 : d.nreg 217151 < d.nreg 217153
        · refine spec_ifLtN_true c3 ?_
          refine spec_use (auto posLtCore_exec d) ?_
          grind
        · refine spec_ifLtN_false c3 ?_
          by_cases c4 : d.nreg 217153 < d.nreg 217151
          · refine spec_ifLtN_true c4 ?_
            refine spec_use (auto posLtCore_exec d) ?_
            grind
          · refine spec_ifLtN_false c4 ?_
            exec_block
            all_goals grind
  exact ⟨d', k, ex, hk, hv, exec_frameB ex wr_posLt⟩
