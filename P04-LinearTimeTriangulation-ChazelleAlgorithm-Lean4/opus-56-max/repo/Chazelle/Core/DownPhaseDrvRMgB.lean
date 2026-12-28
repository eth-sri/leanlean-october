module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRMgA
public import Chazelle.Core.DownPhaseDrvRPlD

/-!
# Down-phase driver (RAM side): merges on a region host, the top of the union

`mgTop`: from the descriptors of two consecutive sub-chains `C₁ = ⟨H.poly Q, 0, m₁⟩` (at
`r219110 + 1`) and `C₂` (at `r219114 + 1`) of the host `H` (handle `r219100`), the top index and
the orientation bit of their union (`L41.whole_topIdx`, `L41.whole_sideBeta`): one height
comparison of the two tops (host points loaded by `NFLoc.hostPt`, compared by the kernel bit
`SweepPrim.kbit`), result in `r219138`, `r219139` (`mgTop_exec`).

Registers (band `bDownDrv`): `219100` `HB`, `219101` the number of points, `219107` the number
of items, `219110` `MD₁`, `219112` `m₁`, `219114` `MD₂`, constants `219140 … 219146` (`0 … 6`),
scratch `219120 … 219139`; band `bLocate`: `NFLoc`'s host registers.
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs BuildRam SignK

@[expose] public section

variable {i HB NP ma : ℕ}

/-- The tops and bits of the two parts; the host environment of `hostPt`. -/
def mgLoad : Stmt :=
  block [.addN 219126 219110 219144, .loadN 219120 219126,
    .addN 219126 219110 219145, .loadN 219123 219126,
    .addN 219126 219114 219144, .loadN 219127 219126,
    .addN 219121 219112 219127,
    .addN 219126 219114 219145, .loadN 219125 219126,
    .copyN 50060 219100, .copyN 50061 219107, .constN 50067 1, .constN 50068 2, .constN 50069 3,
    .constN 50052 0, .copyN 50087 219101, .copyN 50091 219120]

/-- The two top points. -/
def mgPts : Stmt :=
  NFLoc.hostPt ;;
    block [.copyN 219130 50046, .copyN 219131 50047, .copyN 219132 50048,
        .copyN 50091 219121] ;;
      NFLoc.hostPt ;; block [.copyN 219133 50046, .copyN 219134 50047, .copyN 219135 50048]

/-- The top and the bit of the union (the right part's if its top is strictly higher). -/
def mgSel : Stmt :=
  .ifLtN 219136 219141 (block [.copyN 219138 219120, .copyN 219139 219123])
    (block [.copyN 219138 219121, .copyN 219139 219125])

/-- **The top of the union.** -/
def mgTop : Stmt :=
  mgLoad ;; mgPts ;; SweepPrim.kbit 219130 219133 219130 1 219136 ;; mgSel

/-- The constants of the merge steps. -/
structure MgConst (c : Config) : Prop where
  r40 : c.nreg 219140 = 0
  r41 : c.nreg 219141 = 1
  r42 : c.nreg 219142 = 2
  r43 : c.nreg 219143 = 3
  r44 : c.nreg 219144 = 4
  r45 : c.nreg 219145 = 5
  r46 : c.nreg 219146 = 6

/-- The registers `mgTop` writes. -/
def Btop (r : ℕ) : Bool :=
  decide (219120 ≤ r ∧ r ≤ 219139) || decide (10000 ≤ r ∧ r < 10500) ||
    decide (50040 ≤ r ∧ r ≤ 50099)

attribute [grind =] Btop

section exec

variable {P : Polygon} {W : ℕ}

theorem pts_getD_of_get? {l : List SymPt} {sp : SymPt} (h : l[i]? = some sp) :
    l.getD i (.vtx 0) = sp := by
  grind

set_option maxHeartbeats 4000000 in
/-- **The top of the union** of two consecutive sub-chains of the host. -/
theorem mgTop_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) (hK : MgConst c) {H : Host} {C1 C2 : Chain}
    (h00 : c.nreg 219100 = HB) (h01 : c.nreg 219101 = NP) (h07 : c.nreg 219107 = H.length)
    (h12 : c.nreg 219112 = ma) (hHA : HostAt c.nmem HB H) (hwf : HostWF P.n H)
    (hHok : H.length ≤ 64) (hHB : HB + 3 * H.length + 4 ≤ W) (hNP : NP = (H.pts P.n).length)
    (hd1 : ChainDescAt c.nmem (c.nreg 219110 + 1) P.sheared H C1)
    (hd2 : ChainDescAt c.nmem (c.nreg 219114 + 1) P.sheared H C2)
    (hs1 : C1.s = 0) (hm1 : C1.m = ma) (hs2 : C2.s = ma) (hlen : ma + C2.m + 1 ≤ NP)
    (hWa : c.nreg 219110 + 6 ≤ W) (hWb : c.nreg 219114 + 6 ≤ W) :
    runs P W mgTop c (60 * H.length + 330) c',
      c'.nreg 219138 = (if (C2.top).2 ≤ (C1.top).2 then C1.topIdx else C1.m + C2.topIdx) ∧
      c'.nreg 219139 = (if (C2.top).2 ≤ (C1.top).2 then c.nmem (c.nreg 219110 + 5)
        else c.nmem (c.nreg 219114 + 5)) ∧
      FrameB Btop c c' := by
  have_hQn
  have hW3 : P.n + 3 ≤ W := by grind
  have hNW : 2 * NP ≤ W := by
    have h1 := Host.pts_length_le hwf
    have h2 : H.length * P.n ≤ 64 * P.n := Nat.mul_le_mul_right _ hHok
    grind
  have hn3 := hG.1.1
  have hLt := NFLoc.hostWF_pts hwf (by omega)
  set D1 := c.nreg 219110 with hD1
  set D2 := c.nreg 219114 with hD2
  have t1 := hd1.2.2.2.2.1
  have t2 := hd2.2.2.2.2.1
  have ht1 := hm1 ▸ C1.topIdx_le
  have ht2 := C2.topIdx_le
  -- the loads and the host environment
  obtain ⟨c₁, k₁, e₁, hk₁, v20, v23, v21, v25, E₁, s52, n87, k91, g₁⟩ : runsEq P W mgLoad c 17 c₁,
    c₁.nreg 219120 = C1.topIdx ∧ c₁.nreg 219123 = c.nmem (D1 + 5) ∧
      c₁.nreg 219121 = ma + C2.topIdx ∧ c₁.nreg 219125 = c.nmem (D2 + 5) ∧
      NFLoc.HostEnv W HB H.length c.nmem c₁ ∧ c₁.nreg 50052 = 0 ∧ c₁.nreg 50087 = NP ∧
      c₁.nreg 50091 = C1.topIdx ∧ FrameB Btop c c₁ := by
    have q44 := hK.r44; have q45 := hK.r45
    obtain ⟨c₁, k₁, e₁, hk₁, v20, v23, v21, v25, v60, v61, v67, v68, v69, s52, n87, k91, m₁⟩ :
        runsEq P W mgLoad c 17 c₁, c₁.nreg 219120 = C1.topIdx ∧
        c₁.nreg 219123 = c.nmem (D1 + 5) ∧ c₁.nreg 219121 = ma + C2.topIdx ∧
        c₁.nreg 219125 = c.nmem (D2 + 5) ∧ c₁.nreg 50060 = HB ∧ c₁.nreg 50061 = H.length ∧
        c₁.nreg 50067 = 1 ∧ c₁.nreg 50068 = 2 ∧ c₁.nreg 50069 = 3 ∧ c₁.nreg 50052 = 0 ∧
        c₁.nreg 50087 = NP ∧ c₁.nreg 50091 = C1.topIdx ∧ c₁.nmem = c.nmem := by
      exec_block
      all_goals try (config_simp; (try simp only [← hD1, ← hD2, q44, q45, h12, h00, h07, h01, show c.nmem (D1 + 4) = C1.topIdx by omega, show c.nmem (D2 + 4) = C2.topIdx by omega]); omega)
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;>
        grind
    refine ⟨c₁, k₁, e₁, hk₁, v20, v23, v21, v25, ⟨e₁.wb_right, v60, v61, v67, v68, v69, m₁⟩, s52,
      n87, k91, auto exec_frameB⟩
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, E₂, sp₁, hsp₁, in₁⟩ := auto NFLoc.hostPt_exec c₁
  have g₂ := f₂.1
  obtain ⟨c₃, k₃, e₃, hk₃, a₃, k91', g₃, m₃⟩ : runsEq P W (block [.copyN 219130 50046, .copyN 219131 50047, .copyN 219132 50048,
        .copyN 50091 219121]) c₂ 4 c₃,
    c₃.SymPtIn 219130 sp₁ ∧
      c₃.nreg 50091 = ma + C2.topIdx ∧
      (agreesOn r c₃ c₂, ¬ (219130 ≤ r ∧ r ≤ 219132) → r ≠ 50091) ∧
      c₃.nmem = c₂.nmem := by
    have hw₂ := e₂.wb_right
    have q21 : c₂.nreg 219121 = ma + C2.topIdx := by grind
    exec_block
    refine ⟨rfl, NFLoc.symPtIn_copy in₁ (by config_simp) (by config_simp) (by config_simp),
      by grind, fun r h1 h2 => ?_, rfl⟩
    grind
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, E₄, sp₂, hsp₂, in₂⟩ := auto NFLoc.hostPt_exec c₃ ⟨e₃.wb_right, by rwd [g₃, E₂.h60], by rwd [g₃, E₂.h61],
        by rwd [g₃, E₂.h67], by rwd [g₃, E₂.h68],
        by rwd [g₃, E₂.h69], by grind⟩ hHA hwf
    _ _ _ (show c₃.nreg 50052 = 0 by grind)
  have g₄ := f₄.1
  have a₄ : c₄.SymPtIn 219130 sp₁ := auto NFLoc.symPtIn_copy a₃ ((by grind))
  obtain ⟨c₅, k₅, e₅, hk₅, a₅, b₅, g₅⟩ : runsEq P W (block [.copyN 219133 50046, .copyN 219134 50047, .copyN 219135 50048]) c₄ 3 c₅,
    c₅.SymPtIn 219130 sp₁ ∧ c₅.SymPtIn 219133 sp₂ ∧
      (agreesOn r c₅ c₄, ¬ (219133 ≤ r ∧ r ≤ 219135)) ∧ c₅.nmem = c₄.nmem := by
    have hw₄ := e₄.wb_right
    exec_block
    refine ⟨rfl, NFLoc.symPtIn_copy a₄ (by config_simp) (by config_simp) (by config_simp),
      NFLoc.symPtIn_copy in₂ (by config_simp) (by config_simp) (by config_simp), fun r h1 => ?_, rfl⟩
    grind
  -- the comparison
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, b6le, b6⟩ := auto SweepPrim.kbit_exec hG hW3 c₅ e₅.wb_right (op := 1) (dst := 219136) _ _
    _ _ _ _ _ _ a₅ b₅ a₅
  -- the two tops are the loaded points
  have hbit : c₆.nreg 219136 = 1 ↔ ¬ (C2.top).2 ≤ (C1.top).2 := by
    rw [b6, show C1.top = sp₁.eval P.sheared by
        unfold Chain.top
        rw [DownMath.chain_vertex_host hd1.2.1, hs1, hQn, pts_getD_of_get? hsp₁], show C2.top = sp₂.eval P.sheared by
        have h2 := pts_getD_of_get? hsp₂
        rw [Nat.zero_add] at h2
        unfold Chain.top
        rw [DownMath.chain_vertex_host hd2.2.1, hs2, hQn, h2]]; simp only [SignTest, not_le]
  -- the selection
  have hw₆ := e₆.wb_right
  obtain ⟨c₇, k₇, e₇, hk₇, o38, o39, f₇⟩ : runs P W mgSel c₆ 4 c₇,
    c₇.nreg 219138 = (if (C2.top).2 ≤ (C1.top).2 then C1.topIdx else C1.m + C2.topIdx) ∧
      c₇.nreg 219139 = (if (C2.top).2 ≤ (C1.top).2 then c.nmem (D1 + 5) else c.nmem (D2 + 5)) ∧
      FrameB Btop c₆ c₇ := by
    by_cases hc : (C2.top).2 ≤ (C1.top).2
    · obtain ⟨c₇, k₇, e₇, hk₇⟩ : runsEq P W (block [.copyN 219138 219120, .copyN 219139 219123]) c₆ 2 c₇,
      c₇.nreg 219138 = C1.topIdx ∧ c₇.nreg 219139 = c.nmem (D1 + 5) := by
        exec_block
        grind
      have ex7 : Exec P W mgSel c₆ c₇ (k₇ + 1) := .ifLtN_true (by grind [MgConst.r41]) e₇
      refine ⟨c₇, k₇ + 1, ex7, by omega, by grind,
        by grind, auto exec_frameB⟩
    · obtain ⟨c₇, k₇, e₇, hk₇⟩ : runsEq P W (block [.copyN 219138 219121, .copyN 219139 219125]) c₆ 2 c₇,
      c₇.nreg 219138 = ma + C2.topIdx ∧ c₇.nreg 219139 = c.nmem (D2 + 5) := by
        exec_block
        grind
      have ex7 : Exec P W mgSel c₆ c₇ (k₇ + 2) := .ifLtN_false (by grind [MgConst.r41]) e₇
      refine ⟨c₇, k₇ + 2, ex7, by omega, by grind,
        by grind, auto exec_frameB⟩
  refine ⟨c₇, k₁ + (k₂ + (k₃ + (k₄ + k₅)) + (k₆ + k₇)), ?_, ?_, o38, o39, ?_⟩
  · exact e₁ ;; (e₂ ;; e₃ ;; e₄ ;; e₅) ;; e₆ ;; e₇
  · omega
  · have F3 : FrameB Btop c₂ c₃ := auto exec_frameB
    have F5 : FrameB Btop c₄ c₅ := auto exec_frameB
    grind
