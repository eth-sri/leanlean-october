module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXRamC

/-!
# Down phase, extraction (D6), RAM part 4: the bucket of a position

* `posLtF_iff`: `posLtS` decides the key order `PosLt` of two positions;
* `eq2S_exec`, `posLtOn_exec`, `onS_exec`, `bktFS_exec`, `arcRd_exec`: the pieces of `bktBody`;
* `bktS_exec`: the bucket loop over the arcs of the region finds an arc of the region on whose
  closure the position lies, and computes `bktF` for it.
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK
open DrvR (ivB qE)

@[expose] public section

variable {u v a b c e dst n A j AB se sh ee eh : ℕ}

theorem hltF_le (P : Polygon) (u v : ℕ) : hltF P u v ≤ 1 := by
  grind [hltF]

theorem hltF_eq_one {P : Polygon} (hG : P.GoodEnv) (hu : u < P.sheared.n)
    (hv : v < P.sheared.n) : hltF P u v = 1 ↔ (P.sheared.vtx u).2 < (P.sheared.vtx v).2 := by
  rw [auto hlt_iff]; grind [hltF]

open Classical in
/-- **`posLtS` decides the key order** of two positions at vertex heights. -/
theorem posLtF_iff {P : Polygon} (hG : P.GoodEnv) (li : Bool) {x y : WPos}
    (hx : x.edge < P.sheared.n) (hx1 : 1 ≤ x.hgt) (hxn : x.hgt ≤ P.sheared.n) (hy1 : 1 ≤ y.hgt)
    (hyn : y.hgt ≤ P.sheared.n) :
    posLtF P li P.sheared.n x.edge x.hgt y.edge y.hgt = if PosLt P.sheared li x y then 1 else 0 := by
  have h1 := hltF_eq_one hG (DownMath.ivB_lt li hx) (DownMath.ivB_lt li (auto Nat.mod_lt (x.edge + 1)))
  grind [hltF_eq_one, EdgeUp, PosLt, hltF_le, posLtF]

section pieces

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "refine_d2" : tactic => `(tactic| (
    refine ⟨d2, k2, e2, by omega, ?_⟩
    refine ⟨?_, n2.2.1.trans n1.2.1, n2.2.2.1.trans n1.2.2.1, n2.2.2.2.1.trans n1.2.2.2.1,
      n2.2.2.2.2.trans n1.2.2.2.2⟩
    rw [n2.1, n1.1, Machine.upd_upd_same]
    grind))

section
variable (d : Config) (hw : WordsBounded W d)
include hw

/-- `dst := [a = b ∧ c = e]`. -/
theorem eq2S_exec (ha : a ≠ dst)
    (hb : b ≠ dst) (hc : c ≠ dst) (he : e ≠ dst) (hW : 1 ≤ W) :
    runs P W (eq2S a b c e dst) d 10 d', NRegs d d' (upd d.nreg dst
        (if d.nreg a = d.nreg b ∧ d.nreg c = d.nreg e then 1 else 0)) := by
  refine x_mono (x_seq (K₂ := 9) (auto x_const d hw dst 0) fun d1 hw1 n1 => ?_) (by omega)
  obtain ⟨d2, k2, e2, hk2, n2⟩ := x_ifR (P := P) (W := W) (r := dst) (d := d1) (K := 7)
    (fun _ => x_mono (x_skipR d1 hw1 dst) (by omega))
    fun _ => x_ifR (fun _ => x_mono (x_skipR d1 hw1 dst) (by omega))
      fun _ => x_ifR (fun _ => x_mono (x_skipR d1 hw1 dst) (by omega))
        fun _ => x_ifR (fun _ => x_skipR d1 hw1 dst)
          fun _ => auto x_const d1 hw1 dst 1
  refine_d2

/-- `dst := posLt (a, b) (c, e)`. -/
theorem posLtOn_exec {li : Bool}
    (h20 : d.nreg 217020 = n) (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (hae : d.nreg a < n) (hnW : n ≤ W) (hW : 1 ≤ W) (_ha : a < 217150) (hb : b < 217150)
    (hc : c < 217150) (he : e < 217150) :
    runs P W (posLtOn a b c e dst) d 60 d',
      d'.nreg dst = posLtF P li n (d.nreg a) (d.nreg b) (d.nreg c) (d.nreg e) := by
  unfold posLtOn
  obtain ⟨d1, k1, e1, hk1, a50, a51, a52, a53, g1⟩ : runs P W (block [.copyN 217150 a,
      .copyN 217151 b, .copyN 217152 c, .copyN 217153 e]) d 4 d1,
    d1.nreg 217150 = d.nreg a ∧ d1.nreg 217151 = d.nreg b ∧ d1.nreg 217152 = d.nreg c ∧
      d1.nreg 217153 = d.nreg e ∧ (agreesOn r d1 d, r < 217150) := by
    exec_block
    refine ⟨by omega, ?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> config_simp
    · grind
    · grind
    · grind
    · rwd [Machine.upd_other,
        Machine.upd_other,
        Machine.upd_other,
        Machine.upd_other]
  obtain ⟨d2, k2, e2, hk2, v2, -⟩ := auto posLtS_exec (P := P) d1 e1.wb_right
    _ (by rwd [g1, h26]) _
    _ hnW hW
  obtain ⟨d3, k3, e3, hk3, n3⟩ := x_copy (P := P) d2 e2.wb_right dst 217154
  refine ⟨d3, k1 + (k2 + k3), e1 ;; e2 ;; e3, by omega, ?_⟩
  rw [n3.same, v2, a50, a51, a52, a53]

/-- The arc test `onS` on bits. -/
theorem onS_exec (hW : 1 ≤ W) (h27 : d.nreg 217027 = 1) :
    runs P W onS d 16 d',
      NRegs d d' (upd d.nreg 217127 (if d.nreg 217122 < 1 then (if d.nreg 217123 < 1 then
        (if d.nreg 217124 < 1 then (if d.nreg 217125 < 1 then (if d.nreg 217126 < 1 then 0 else 1)
          else 1) else (if d.nreg 217125 < 1 then 0 else (if d.nreg 217126 < 1 then 0 else 1)))
        else 1) else 1)) := by
  refine x_mono (x_seq (K₂ := 15) (auto x_const d hw 217127 0) fun d1 hw1 n1 => ?_)
    (by omega)
  have s0 := fun (K : ℕ) (hK : 1 ≤ K) => x_mono (P := P) (x_skipR d1 hw1 217127) hK
  have s1 := fun (K : ℕ) (hK : 1 ≤ K) => x_mono (P := P) (auto x_const d1 hw1 217127 1) hK
  obtain ⟨d2, k2, e2, hk2, n2⟩ := x_ifR (P := P) (W := W) (r := 217127) (d := d1) (K := 13)
    (fun _ => x_ifR (fun _ => x_ifR
        (fun _ => x_ifR (fun _ => x_ifR (fun _ => s0 5 (by omega)) fun _ => s1 5 (by omega))
          fun _ => s1 7 (by omega))
        fun _ => x_ifR (fun _ => s0 7 (by omega))
          fun _ => x_ifR (fun _ => s0 5 (by omega)) fun _ => s1 5 (by omega))
      fun _ => s1 11 (by omega))
    fun _ => s1 13 (by omega)
  refine_d2

end

/-- The registers `bktFS` writes. -/
def BbktF (r : ℕ) : Bool := decide (r = 217112 ∨ r = 217128)

attribute [grind =] BbktF

theorem wr_bktF : wr BbktF bktFS = true := by decide

/-- **The bucket formula.** -/
theorem bktFS_exec (d : Config) (hw : WordsBounded W d) (hj : j < A)
    (hAW : 2 * A + 2 ≤ W) (h27 : d.nreg 217027 = 1) (h30 : d.nreg 217030 = A)
    (h44 : d.nreg 217044 = 2) (h16 : d.nreg 217116 = j) :
    runs P W bktFS d 12 d', d'.nreg 217112 = (if d.nreg 217122 < 1 then (if d.nreg 217123 < 1 then
        (if d.nreg 217125 < 1 then 0 else 2 * j + 2) else 2 * ((j + 1) % A) + 1) else 2 * j + 1) ∧
      FrameB BbktF d d' := by
  obtain ⟨d', k, ex, hk, hv⟩ : runs P W bktFS d 12 d',
    d'.nreg 217112 = (if d.nreg 217122 < 1 then (if d.nreg 217123 < 1 then
        (if d.nreg 217125 < 1 then 0 else 2 * j + 2) else 2 * ((j + 1) % A) + 1)
          else 2 * j + 1) := by
    unfold bktFS
    by_cases c1 : d.nreg 217122 < 1
    · refine spec_ifLtN_true (by omega) ?_
      by_cases c2 : d.nreg 217123 < 1
      · refine spec_ifLtN_true (by omega) ?_
        by_cases c3 : d.nreg 217125 < 1
        · refine_spec_ifLtN_true
          all_goals grind
        · refine_spec_ifLtN_false_2
          all_goals grind
      · refine spec_ifLtN_false (by omega) ?_
        refine spec_seq ?_
        exec_block
        · omega
        by_cases c4 : j + 1 < A
        · refine_spec_ifLtN_true_3
          · grind
          · grind
          · refine ⟨by omega, ?_⟩; config_simp
            rw [ite_eq_left c1, ite_eq_right c2, Nat.mod_eq_of_lt c4]; omega
        · refine_spec_ifLtN_false
          · omega
          · refine ⟨by omega, ?_⟩; config_simp
            have h0 : (j + 1) % A = 0 := by rw [show j + 1 = A by omega, Nat.mod_self]
            grind
    · refine_spec_ifLtN_false_2
      all_goals grind
  exact ⟨d', k, ex, hk, hv, exec_frameB ex wr_bktF⟩

/-- The registers `arcRdS` writes. -/
def Brd (r : ℕ) : Bool := decide ((217116 ≤ r ∧ r ≤ 217121) ∨ r = 217128)

attribute [grind =] Brd

theorem wr_arcRd : wr Brd arcRdS = true := by decide

/-- **Read arc `j`** (the region list entry at `217114`). -/
theorem arcRd_exec (d : Config) (hw : WordsBounded W d)
    (h14 : d.nmem (d.nreg 217114) = j) (h27 : d.nreg 217027 = 1) (h31 : d.nreg 217031 = AB)
    (hAW : AB + 5 * j + 4 ≤ W) (m1 : d.nmem (AB + 5 * j + 1) = se)
    (m2 : d.nmem (AB + 5 * j + 2) = sh) (m3 : d.nmem (AB + 5 * j + 3) = ee)
    (m4 : d.nmem (AB + 5 * j + 4) = eh) :
    runs P W arcRdS d 13 d', d'.nreg 217116 = j ∧ d'.nreg 217118 = se ∧
      d'.nreg 217119 = sh ∧ d'.nreg 217120 = ee ∧ d'.nreg 217121 = eh ∧ FrameB Brd d d' := by
  have k3 : ∀ a, a = AB + 5 * j + 3 → d.nmem a = ee := by grind
  have k4 : ∀ a, a = AB + 5 * j + 4 → d.nmem a = eh := by grind
  obtain ⟨d', k, ex, hk, v16, v18, v19, v20, v21⟩ : runs P W arcRdS d 13 d',
    d'.nreg 217116 = j ∧ d'.nreg 217118 = se ∧ d'.nreg 217119 = sh ∧ d'.nreg 217120 = ee ∧
      d'.nreg 217121 = eh := by
    exec_block <;> config_simp <;> grind
  exact ⟨d', k, ex, hk, v16, v18, v19, v20, v21, exec_frameB ex wr_arcRd⟩
