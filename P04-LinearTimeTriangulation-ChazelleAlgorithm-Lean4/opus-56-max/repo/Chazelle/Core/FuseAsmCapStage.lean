module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmPtStage

/-!
# WP-F fusion assembly, part 19: the cap query

* `capS`: `capPrim` on the whole chain at the shared vertex (`k = m₁`, read from the descriptor
  of `C₁`); its four answers are saved in `70140 … 70143` (`capS_exec`).
* `capB D K`: the point query at the walk position `(6 + tpos Cᵢ k, code)` of the chain of the
  descriptor in `D` (`k` in register `K`, the code in `70142`, the direction in `70143`)
  (`capB_exec`).
* `capQ₀`, `capQ₁`: the cap query of side `0` (if the shared vertex is an extremum whose nearer
  arm is `w`) and of side `1` (nearer arm `u`) (`capQ₀_exec`, `capQ₁_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs SweepPrim MergeAsm

@[expose] public section

variable {P : Polygon} {W D K kk code ρ LB : ℕ} {H H' : Host} {pre : List (ℕ × ℕ × ℕ)}

theorem capOrigin_snd (J : Merge.Junction) (hgen : SharedGeneric J) :
    J.capOrigin.2 = J.capNear.2 := by
  grind [Merge.Junction.capFar, SharedGeneric, Merge.Junction.capOrigin]

/-- The point query at a walk position of the chain of the descriptor in `D`. -/
def capB (D K : ℕ) : Stmt :=
  block [.copyN 50200 D, .copyN 50110 K] ;; tposS ;;
    block [.copyN 50202 70142, .copyN 50203 70143, .subN 70124 70142 70105] ;; ptQ

/-- The cost bound of `capB`. -/
def capBCost : ℕ := 35100

attribute [grind =] capBCost

set_option maxHeartbeats 16000000 in
theorem capB_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W)
    (hK : 70000 ≤ K ∧ K < 70200)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg D)) (J : Merge.Junction) (i : ℕ)
 (hC : ChainDescAt c.nmem (c.nreg D) P.sheared H (J.sideChain i))
    (hP : J.P.Simple) (hk : c.nreg K = kk) (hkk : kk ≤ (J.sideChain i).m)
    (h42 : c.nreg 70142 = code) (h1c : 1 ≤ code) (hcn : code ≤ P.n) (h43 : c.nreg 70143 = ρ)
    {z : Point}
    (hgeo : (J.sideChain i).model.pos P.sheared ⟨6 + (J.sideChain i).tpos kk, code⟩ = z ∧
      0 ≤ (J.sideChain i).model.param P.sheared ⟨6 + (J.sideChain i).tpos kk, code⟩ ∧
      (J.sideChain i).model.param P.sheared ⟨6 + (J.sideChain i).tpos kk, code⟩ < 1 ∧
      z ∈ (J.sideChain i).set)
    (hhv : (P.sheared.vtx (code - 1)).2 = z.2)
    (h05 : c.nreg 70105 = 1) (h08 : c.nreg 70108 = 0)
    (hA : c.nreg ALLOC = LB + 3 * pre.length) (h28 : c.nreg 70128 = pre.length)
    (hL : ChordListAt c.nmem LB pre) (hroom : c.nreg ALLOC + capBCost ≤ W)
    (hcW : pre.length + 2 ≤ W) :
    ∃ c' k l, Exec P W (capB D K) c c' k ∧ k ≤ capBCost ∧ 3 * l.length ≤ k ∧ l.length ≤ 1 ∧
      c'.nreg ALLOC = LB + 3 * (pre ++ l).length ∧
      c'.nreg 70128 = (pre ++ l).length ∧
      ChordListAt c'.nmem LB (pre ++ l) ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bpt r = false) ∧ (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧
      PtAns J P.sheared i z (dirOf ρ) l := by
  set C := J.sideChain i with hCdef
  obtain ⟨hB5, hwf'⟩ := hwf
  have hm := chain_m_le ⟨hB5, hwf'⟩ hC
  have_hn
  obtain ⟨X, hX⟩ : ∃ X, c.nreg D = X := by grind
  rw [hX] at hC hB5 hwf'
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.copyN 50200 D, .copyN 50110 K]) c 2 c₁,
    (c₁.nreg 50200 = X ∧ c₁.nreg 50110 = kk ∧
        keeps c₁ c [50200, 50110] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block
    grind
  obtain ⟨q00, q10, qr₁, qm₁, qrr₁, qrm₁, qo₁⟩ := q
  obtain ⟨c₂, k₂, e₂, hk₂, q21, F₂⟩ := auto tposS_exec (P := P) c₁ e₁.wb_right (by rwa [q00, qm₁])
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W (block [.copyN 50202 70142,
      .copyN 50203 70143, .subN 70124 70142 70105]) c₂ 3 c₃,
    (c₃.nreg 50202 = code ∧ c₃.nreg 50203 = ρ ∧ c₃.nreg 70124 = code - 1 ∧
        keeps c₃ c₂ [50202, 50203, 70124] ∧
        c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂) := by
    exec_block
    grind
  obtain ⟨q32, q33, q24, qr₃, qm₃, qrr₃, qrm₃, qo₃⟩ := q
  have k₃r : agreesOn r c₃ c, Bpt r = false := by grind
  have a₃ : c₃.nreg ALLOC = c.nreg ALLOC := by
    grind
  have r301 : c₃.nreg 50201 = 6 + C.tpos kk := by
    grind
  obtain ⟨hpos, hp0, hp1, hzs⟩ := hgeo
  obtain ⟨c₄, k₄, l, e₄, hk₄, hk₄', hl, a₄, n₄, L₄, m₄, r₄, rr₄, rm₄, o₄, res⟩ :=
    auto ptQ_exec c₃ e₃.wb_right hG _
      (by grind [ChainWF]) (by rwa [show c₃.nreg 50200 = X by
                                   grind, show c₃.nmem = c.nmem by grind])
      ⟨⟨by rw [r301]; exact vpos_edge C kk, ⟨by grind,
        by grind, by grind⟩,
        by rw [r301, q32, hpos]; exact abs_snd_lt_radius C hzs⟩, by rw [hCdef, sideChain_P]; omega, by grind⟩
      _ _
      (by rw [a₃, hA])
  rw [r301, q32, q33, q24] at res
  refine ⟨c₄, _, l, e₁ ;; e₂ ;; e₃ ;; e₄, by grind, by omega, hl, a₄, n₄, L₄,
    fun a ha => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · rw [rm₄, qrm₃, F₂.2.2.2.1, qrm₁]
  · rw [o₄, qo₃, F₂.2.2.2.2, qo₁]
  · exact auto ptAns_of_res J P i

/-! ## The cap data -/

/-- `capPrim` on the whole chain at the shared vertex, answers saved in `70140 … 70143`. -/
def capS : Stmt :=
  block [.copyN 50200 70002, .constN 70131 2, .addN 70132 70000 70131, .loadN 70126 70132,
      .copyN 50201 70126] ;;
    capPrim ;; block [.copyN 70140 50210, .copyN 70141 50211, .copyN 70142 50212,
      .copyN 70143 50213]

/-- The registers written by `capS`. -/
def Bcs (r : ℕ) : Bool := Bprim r || r == 50200 || r == 50201 || r == 70126 || r == 70131 ||
  r == 70132 || decide (70140 ≤ r ∧ r < 70144)

attribute [grind =] Bcs

/-- The cap data in the registers. -/
structure CapRegs (P : Polygon) (J : Merge.Junction) (c : Config) : Prop where
  m1 : c.nreg 70126 = J.m₁
  ext : BitIs c 70140 (SharedExtremum J)
  near : SharedExtremum J → BitIs c 70141 (NearU J)
  code1 : 1 ≤ c.nreg 70142
  coden : c.nreg 70142 ≤ P.n
  ht : SharedExtremum J → (P.sheared.vtx (c.nreg 70142 - 1)).2 = J.capNear.2
  dir : SharedExtremum J → BitIs c 70143 (¬ J.capNear.1 < J.capOrigin.1)

theorem CapRegs.keep {J : Merge.Junction} {c c' : Config} (h : CapRegs P J c)
    (hr : agreesOn r c' c, (r = 70126 ∨ (70140 ≤ r ∧ r < 70144))) :
    CapRegs P J c' :=
  ⟨by grind [m1],
    auto h.ext.of_eq,
    fun hx => auto (h.near hx).of_eq,
    by grind [code1],
    by rwd [hr]; exact h.coden,
    fun hx => by grind [ht],
    fun hx => auto (h.dir hx).of_eq⟩

theorem capS_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) (J : Merge.Junction) (hgen : SharedGeneric J)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70002))
    (hCw : ChainDescAt c.nmem (c.nreg 70002) P.sheared H J.whole)
    (hC0 : ChainDescAt c.nmem (c.nreg 70000) P.sheared H' J.left)
    (hX0 : c.nreg 70000 + 5 ≤ W) (hroom : c.nreg ALLOC + 10200 ≤ W) :
    runs P W capS c 10200 c', CapRegs P J c' ∧ c'.nmem = c.nmem ∧
      (agreesOn r c' c, Bcs r = false) ∧ (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨X, hX⟩ : ∃ X, c.nreg 70002 = X := by grind
  obtain ⟨X0, hX0'⟩ : ∃ X, c.nreg 70000 = X := by grind
  rw [hX] at hwf hCw
  rw [hX0'] at hC0 hX0
  have hm2 : c.nmem (X0 + 2) = J.m₁ := hC0.2.2.2.1
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.copyN 50200 70002, .constN 70131 2,
      .addN 70132 70000 70131, .loadN 70126 70132, .copyN 50201 70126]) c 5 c₁,
    (c₁.nreg 50200 = X ∧ c₁.nreg 70126 = J.m₁ ∧ c₁.nreg 50201 = J.m₁ ∧
        keeps c₁ c [50200, 50201, 70126, 70131, 70132] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block
    all_goals grind
  obtain ⟨q00, q26, q01, qr₁, qm₁, qrr₁⟩ := q
  have hm1 := J.one_le_m₁
  have hm2' := J.one_le_m₂
  obtain ⟨c₂, k₂, e₂, hk₂, hout, F₂⟩ := auto primRun capPrim_meets wr_capPrim c₁ e₁.wb_right hG hHW
    _ (by rwa [q00, qm₁])
    (show 1 ≤ c₁.nreg 50201 ∧ c₁.nreg 50201 + 1 ≤ J.whole.m by
      grind [Merge.Junction.whole])
  simp only [CapOut] at hout
  rw [q01] at hout
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hout
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W (block [.copyN 70140 50210,
      .copyN 70141 50211, .copyN 70142 50212, .copyN 70143 50213]) c₂ 4 c₃,
    (c₃.nreg 70140 = c₂.nreg 50210 ∧ c₃.nreg 70141 = c₂.nreg 50211 ∧
        c₃.nreg 70142 = c₂.nreg 50212 ∧ c₃.nreg 70143 = c₂.nreg 50213 ∧
        keeps c₃ c₂ [70140, 70141, 70142, 70143] ∧
        c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂) := by
    exec_block
    grind
  obtain ⟨t40, t41, t42, t43, qr₃⟩ := q
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ⟨?_, o1.of_eq t40, fun hx => (o2 hx).of_eq t41,
    by omega, by omega, fun hx => by rw [t42]; exact o5 hx,
    fun hx => (o6 hx hgen.2.2).of_eq t43⟩, by grind, fun r hr => ?_,
    by grind⟩
  all_goals grind

/-- The cap query of side `0`. -/
def capQ₀ : Stmt := .ifLtN 70108 70140 (.ifLtN 70141 70105 (capB 70000 70126) .skip) .skip

/-- The cap query of side `1`. -/
def capQ₁ : Stmt := .ifLtN 70108 70140 (.ifLtN 70108 70141 (capB 70001 70108) .skip) .skip

set_option hygiene false

local macro "have_hX_2" : tactic => `(tactic| (
    have hX : ¬ SharedExtremum J := fun h => hx (hR.ext.2.2 h)
    refine ⟨c, _, [], .ifLtN_false (by have := hR.ext.1; omega) (.skip hw), by omega, by simp, by simp,
      by grind, by grind, by grind, by omega, by omega,
      by grind, rfl, rfl, by grind, fun _ => rfl⟩))

local macro "refine_c_3" : tactic => `(tactic| (
    refine ⟨c, _, [], auto .ifLtN_true _ (auto .ifLtN_false _ (.skip hw)),
      by omega, by simp, by simp, by grind, by grind,
      by grind, by omega, by omega, by grind, rfl, rfl,
      by grind, fun _ => rfl⟩))

local macro "rw_capDir_eq" : tactic => `(tactic| (
    rw [capDir_eq J (hR.dir hX)] at hans
    exact ⟨c', _, l, auto .ifLtN_true _ (auto .ifLtN_true), by omega, by omega, hl, a', n', L', m',
      r', rr',
      rm', o', by grind⟩))

local macro "have_hU_3" : tactic => `(tactic| (
    have hU : ¬ NearU J := fun h => hu (e41.2.2 h)
    have h41 : c.nreg 70141 = 0 := by have := e41.1; omega))

section
variable (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv) (hHW : hostWords P.n ≤ W)
  (J : Merge.Junction) (hP : J.P.Simple) (hgen : SharedGeneric J)
include hw hG hHW hP hgen

theorem capQ₀_exec
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70000))
    (hC : ChainDescAt c.nmem (c.nreg 70000) P.sheared H J.left) (hR : CapRegs P J c)
    (h05 : c.nreg 70105 = 1) (h08 : c.nreg 70108 = 0)
    (hA : c.nreg ALLOC = LB + 3 * pre.length) (h28 : c.nreg 70128 = pre.length)
    (hL : ChordListAt c.nmem LB pre) (hroom : c.nreg ALLOC + capBCost ≤ W)
    (hcW : pre.length + 2 ≤ W) :
    ∃ c' k l, Exec P W capQ₀ c c' k ∧ k ≤ capBCost + 4 ∧ 3 * l.length ≤ k ∧ l.length ≤ 1 ∧
      c'.nreg ALLOC = LB + 3 * (pre ++ l).length ∧
      c'.nreg 70128 = (pre ++ l).length ∧
      ChordListAt c'.nmem LB (pre ++ l) ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bpt r = false) ∧ (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧
      (SharedExtremum J → ¬ NearU J → PtAns J P.sheared 0 J.capOrigin J.capDir l) ∧ (¬ (SharedExtremum J ∧ ¬ NearU J) → l = []) := by
  by_cases hx : c.nreg 70140 = 1
  · have hX := hR.ext.2.1 hx
    have e41 := hR.near hX
    by_cases hu : c.nreg 70141 = 1
    · have hU := e41.2.1 hu
      refine_c_3
    · have_hU_3
      obtain ⟨h1c, hcn, hht⟩ := And.intro hR.code1 (And.intro hR.coden (hR.ht hX))
      have hgeo := auto capPos₀ J P.sheared
      rw [show c.nreg 70142 - 1 + 1 = c.nreg 70142 by omega] at hgeo
      obtain ⟨c', k, l, e, hk, hk', hl, a', n', L', m', r', rr', rm', o', hans⟩ :=
        auto capB_exec c hw hG hHW _
          hwf J 0 hC hP hR.m1 (by show J.m₁ ≤ J.m₁; omega) rfl h1c hcn rfl hgeo
          (by rw [capOrigin_snd J hgen]; omega)
      rw_capDir_eq
  · have_hX_2

theorem capQ₁_exec
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70001))
    (hC : ChainDescAt c.nmem (c.nreg 70001) P.sheared H J.right) (hR : CapRegs P J c)
    (h05 : c.nreg 70105 = 1) (h08 : c.nreg 70108 = 0)
    (hA : c.nreg ALLOC = LB + 3 * pre.length) (h28 : c.nreg 70128 = pre.length)
    (hL : ChordListAt c.nmem LB pre) (hroom : c.nreg ALLOC + capBCost ≤ W)
    (hcW : pre.length + 2 ≤ W) :
    ∃ c' k l, Exec P W capQ₁ c c' k ∧ k ≤ capBCost + 4 ∧ 3 * l.length ≤ k ∧ l.length ≤ 1 ∧
      c'.nreg ALLOC = LB + 3 * (pre ++ l).length ∧
      c'.nreg 70128 = (pre ++ l).length ∧
      ChordListAt c'.nmem LB (pre ++ l) ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bpt r = false) ∧ (∀ r, BR r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧
      (SharedExtremum J → NearU J → PtAns J P.sheared 1 J.capOrigin J.capDir l) ∧ (¬ (SharedExtremum J ∧ NearU J) → l = []) := by
  by_cases hx : c.nreg 70140 = 1
  · have hX := hR.ext.2.1 hx
    have e41 := hR.near hX
    by_cases hu : c.nreg 70141 = 1
    · have hU := e41.2.1 hu
      obtain ⟨h1c, hcn, hht⟩ := And.intro hR.code1 (And.intro hR.coden (hR.ht hX))
      have hgeo := auto capPos₁ J P.sheared
      rw [show c.nreg 70142 - 1 + 1 = c.nreg 70142 by omega] at hgeo
      obtain ⟨c', k, l, e, hk, hk', hl, a', n', L', m', r', rr', rm', o', hans⟩ :=
        auto capB_exec c hw hG hHW _
          hwf J 1 hC hP h08 (Nat.zero_le _) rfl h1c hcn rfl hgeo
          (by rw [capOrigin_snd J hgen]; omega)
      rw_capDir_eq
    · have_hU_3
      refine_c_3
  · have_hX_2
