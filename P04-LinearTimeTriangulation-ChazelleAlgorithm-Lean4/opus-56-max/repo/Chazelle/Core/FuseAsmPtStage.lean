module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmPtRam
public import Chazelle.Core.MergeAsmDesc

/-!
# WP-F fusion assembly, part 18: the vertex queries

`vtxPts D off`: for the chain `C` of the descriptor whose address is in register `D` and the
vertex `k` stored at `D + off` (`off = 2`: the last vertex `m`; `off = 3`: the top), the point
queries at `C.vertex k` in both directions (`vtxPts_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs SweepPrim WalkEmbed MergeAsm

@[expose] public section

variable {e h ρ hv W D off kk LB : ℕ} {l pre : List (ℕ × ℕ × ℕ)}

/-- **From the outcome of `ptQ` to the answer of a point query.** -/
theorem ptAns_of_res (J : Merge.Junction) (P : Polygon) (i : ℕ) (hP : J.P.Simple)
 (hres : PtRes P (J.sideChain i) e h ρ hv l) {z : Point}
    (hz : (J.sideChain i).model.pos P.sheared ⟨e, h⟩ = z) (hzs : z ∈ (J.sideChain i).set)
    (hhv : (P.sheared.vtx hv).2 = z.2) (hvn : hv < P.sheared.n) :
    PtAns J P.sheared i z (dirOf ρ) l := by
  rcases hres with ⟨rfl, hno⟩ | ⟨e', h', rfl, harr⟩
  · rw [hz] at hno
    exact ptAns_none J P.sheared hP i hzs ((J.sideChain i).snd_le_top_of_mem_set hzs) hno
  · rw [hz] at harr
    exact ptAns_some J P.sheared i harr hhv hvn ((J.sideChain i).snd_le_top_of_mem_set hzs)

theorem dirOf_one : dirOf 1 = 1 := by simp [dirOf]

theorem dirOf_zero : dirOf 0 = -1 := by simp [dirOf]

/-- The registers that the point queries may write outside the primitive bands. -/
def Bpt (r : ℕ) : Bool := Bprim r || decide (50200 ≤ r ∧ r < 50210) ||
  decide (70120 ≤ r ∧ r < 70126) || decide (70127 ≤ r ∧ r < 70140) || r == ALLOC

/-- The real registers that the point queries may write. -/
def BR (r : ℕ) : Bool := Bprim r || Btp r

/-- The vertex queries at the vertex stored at `D + off`. -/
def vtxPts (D off : ℕ) : Stmt :=
  block [.copyN 50200 D, .constN 70131 off, .addN 70132 D 70131, .loadN 70125 70132,
      .copyN 50201 70125] ;;
    hvPrim ;; block [.copyN 70124 50210, .copyN 50110 70125] ;; tposS ;;
      block [.constN 50202 0, .constN 50203 1] ;; ptQ ;;
        block [.constN 50203 0] ;; ptQ

/-- The cost bound of `vtxPts`. -/
def vtxCost : ℕ := 74000

attribute [grind =] Bpt BR vtxCost

set_option maxHeartbeats 16000000 in
theorem vtxPts_exec {P : Polygon} (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) (hD : 70000 ≤ D ∧ D < 70100) (hoff : off ≤ 4)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg D)) (J : Merge.Junction) (i : ℕ)
    {H : Host} (hC : ChainDescAt c.nmem (c.nreg D) P.sheared H (J.sideChain i))
    (hP : J.P.Simple) (hk : c.nmem (c.nreg D + off) = kk)
    (hkk : kk ≤ (J.sideChain i).m) (h05 : c.nreg 70105 = 1) (h08 : c.nreg 70108 = 0)
    (hA : c.nreg ALLOC = LB + 3 * pre.length) (h28 : c.nreg 70128 = pre.length)
    (hL : ChordListAt c.nmem LB pre) (hroom : c.nreg ALLOC + vtxCost ≤ W)
    (hcW : pre.length + 2 ≤ W) :
    ∃ c' k l₁ l₀, Exec P W (vtxPts D off) c c' k ∧ k ≤ vtxCost ∧
      3 * (l₁.length + l₀.length) ≤ k ∧ l₁.length ≤ 1 ∧
      l₀.length ≤ 1 ∧
      c'.nreg ALLOC = LB + 3 * (pre ++ l₁ ++ l₀).length ∧
      c'.nreg 70128 = (pre ++ l₁ ++ l₀).length ∧
      ChordListAt c'.nmem LB (pre ++ l₁ ++ l₀) ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bpt r = false) ∧ (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧
      PtAns J P.sheared i ((J.sideChain i).vertex kk) 1 l₁ ∧
      PtAns J P.sheared i ((J.sideChain i).vertex kk) (-1) l₀ := by
  set C := J.sideChain i with hCdef
  obtain ⟨hB5, hwf'⟩ := hwf
  have hm := chain_m_le ⟨hB5, hwf'⟩ hC
  have_hn
  unfold hostWords at hHW
  obtain ⟨X, hX⟩ : ∃ X, c.nreg D = X := by grind
  rw [hX] at hC hk hB5 hwf'
  -- the vertex index
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.copyN 50200 D, .constN 70131 off,
      .addN 70132 D 70131, .loadN 70125 70132, .copyN 50201 70125]) c 5 c₁,
    (c₁.nreg 50200 = X ∧ c₁.nreg 70125 = kk ∧ c₁.nreg 50201 = kk ∧
        keeps c₁ c [50200, 50201, 70125, 70131, 70132] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block
    all_goals grind
  obtain ⟨q00, q26, q01, qr₁, qm₁, qrr₁⟩ := q
  have a₁ : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  -- the height of the vertex
  obtain ⟨c₂, k₂, e₂, hk₂, ⟨hv₁, hv₂⟩, F₂⟩ := auto primRun hvPrim_meets wr_hvPrim c₁ e₁.wb_right hG
    _ (by grind [ChainWF])
    (by rw [q00, qm₁]; exact hC) (show c₁.nreg 50201 ≤ C.m by omega)
  rw [q01] at hv₂
  have w₂ := e₂.wb_right
  obtain ⟨hv, hhv⟩ : ∃ hv, c₂.nreg 50210 = hv := by grind
  rw [hhv] at hv₁ hv₂
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W (block [.copyN 70124 50210,
      .copyN 50110 70125]) c₂ 2 c₃,
    (c₃.nreg 70124 = hv ∧ c₃.nreg 50110 = kk ∧
        keeps c₃ c₂ [70124, 50110] ∧
        c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂) := by
    have r26 : c₂.nreg 70125 = kk := by grind
    exec_block
    grind
  obtain ⟨q24, q10, qr₃⟩ := q
  have r00 : c₃.nreg 50200 = X := by
    grind
  -- the walk position
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto tposS_exec (P := P) c₃ e₃.wb_right (by rw [r00, show c₃.nmem = c.nmem by grind]; exact hC)
  have w₄ := e₄.wb_right
  obtain ⟨c₅, k₅, e₅, hk₅, q⟩ : runsEq P W (block [.constN 50202 0, .constN 50203 1]) c₄ 2 c₅,
    (c₅.nreg 50202 = 0 ∧ c₅.nreg 50203 = 1 ∧
        keeps c₅ c₄ [50202, 50203] ∧
        c₅.nmem = c₄.nmem ∧ sameRest c₅ c₄) := by
    exec_block
    all_goals grind
  obtain ⟨q52, q53⟩ := q
  have m₅ : c₅.nmem = c.nmem := by grind
  -- registers kept from `c` to `c₅`
  have k₅r : agreesOn r c₅ c, Bpt r = false := by grind
  have a₅ : c₅.nreg ALLOC = c.nreg ALLOC := by
    grind
  have r500 : c₅.nreg 50200 = X := by
    grind
  have r501 : c₅.nreg 50201 = 6 + C.tpos kk := by grind
  have r524 : c₅.nreg 70124 = hv := by
    grind
  have hvpos : C.model.pos P.sheared ⟨6 + C.tpos kk, 0⟩ = C.vertex kk := vpos C _ hkk
  have hzs : C.vertex kk ∈ C.set := C.vertex_mem_set hkk
  have hin : ∀ c' : Config, c'.nreg 50201 = 6 + C.tpos kk → c'.nreg 50202 = 0 →
      ArrIn P W C c' := fun c' h1 h2 => ⟨⟨by rw [h1]; exact vpos_edge C kk,
      ⟨by grind [Model.param], by rw [h1, h2]; exact zero_lt_one,
        by grind⟩,
      by rw [h1, h2, hvpos]; exact abs_snd_lt_radius C hzs⟩, by rw [hCdef, sideChain_P]; omega, by omega⟩
  -- direction `1`
  obtain ⟨c₆, k₆, l₁, e₆, hk₆, hk₆', hl₁, a₆⟩ :=
    auto ptQ_exec (P := P) c₅ e₅.wb_right hG _
      (by rw [r500, a₅, m₅]; grind [ChainWF]) (by rw [r500, m₅]; exact hC)
      (hin c₅ r501 q52) _ _
      (by rw [a₅, hA])
  have w₆ := e₆.wb_right
  obtain ⟨c₇, k₇, e₇, hk₇, q73, qr₇, qm₇, qrr₇⟩ : runsEq P W (block [.constN 50203 0]) c₆ 1 c₇,
    c₇.nreg 50203 = 0 ∧
      keeps c₇ c₆ [50203] ∧
      c₇.nmem = c₆.nmem ∧ sameRest c₇ c₆ := by
    exec_block
    all_goals grind
  have w₇ := e₇.wb_right
  have k67 : agreesOn r c₇ c₅, Bprim r = false → r ≠ 70128 → r ≠ 70129 → r ≠ ALLOC → r ≠ 50203 := by grind
  have a₇ : c₇.nreg ALLOC = LB + 3 * (pre ++ l₁).length := by grind
  -- direction `0`
  obtain ⟨c₈, k₈, l₀, e₈, hk₈, hk₈', hl₀, a₈, n₈, L₈, m₈, r₈, rr₈, rm₈, o₈, res₀⟩ :=
    ptQ_exec (P := P) c₇ w₇ hG (by grind)
      (by
        rw [auto k67 50200, r500, qm₇]
        exact auto chainWF_copy ⟨hB5, hwf'⟩)
      (by
        rw [auto k67 50200, r500, qm₇]
        obtain ⟨-, -, hEb, -⟩ := hwf' H C hC
        exact auto chainDescAt_copy)
      (by grind)
      (by rw [k67 70105 (by decide) (by decide) (by decide) (by decide) (by decide),
        k₅r _ (by decide), h05])
      (by rw [k67 70108 (by decide) (by decide) (by decide) (by decide) (by decide),
        k₅r _ (by decide), h08])
      a₇ (by grind) (by grind)
      (by grind)
      (by rw [k67 70124 (by decide) (by decide) (by decide) (by decide) (by decide), r524]; omega)
      (by grind)
  rw [auto k67 50201,
    auto k67 50202,
    k67 70124 (by decide) (by decide) (by decide) (by decide) (by decide), r501, q52, r524, q73]
    at res₀
  refine ⟨c₈, _, l₁, l₀, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by grind, by omega, hl₁, hl₀, a₈, n₈, L₈,
    by grind, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  all_goals grind [ptAns_of_res, dirOf_one, dirOf_zero]
