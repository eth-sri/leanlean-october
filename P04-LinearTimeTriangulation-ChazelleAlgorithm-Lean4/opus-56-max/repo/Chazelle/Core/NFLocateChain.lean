module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFLocateHost

/-!
# Double identification: the direction of the query edge, chain model (WP-C, target 2)

The walk of the chain model `chainModel C` is `C.sideWalk C.sideBeta`: edges `0 … 4` along the
box, `5` down the slit, `6 … 2m + 5` the tour of the double boundary from the top vertex, `2m + 6`
up the slit.  The directions of the box and slit edges are constants (`chain_dirCode_small`,
`chain_dirCode_last`: box corners at heights `± radius`, the slit top at `radius`, the top vertex
below it).  For a tour edge `6 + i` the two walk vertices are the chain vertices
`sideIdx β i = sideE m j` and `sideIdx β (i + 1) = sideE m (j + 1)`, `j = (S + i) mod 2m`,
`S = sideS β` (`T` or `2m - T` for the top index `T` of the descriptor), i.e. the host points of
indices `(s + k) mod N` (`chain_dirCode_tour`); `chainDir` computes them with `NFLocateHost`
and compares their heights with `dirTail`.

The descriptor must be well formed (`chainDir_exec`): host within the word bound and
well formed (`HostWF`), start `C.s < N` for the number `N` of host points, `2 N ≤ W` (all index
arithmetic stays below the word bound).
-/

namespace Chazelle.Core.NFLoc

open Machine Machine.Stmt Programs SignK WalkKey
open Chazelle.Chain (sideE)

@[expose] public section

/-! ## The walk of the chain model -/

section walk
variable {a b : ℝ} {e i S m : ℕ}

variable (C : Chain)

theorem dirOf_lt (h : a < b) : dirOf a b = 1 := by
  grind [dirOf]

theorem dirOf_gt (h : b < a) : dirOf a b = 2 := by
  grind [dirOf]

theorem dirOf_self (a : ℝ) : dirOf a a = 0 := by
  grind [dirOf]

/-- The walk vertex heights of the box and slit edges. -/
theorem chain_dirCode_small (he : e < 6) :
    dirCode C.model e = if e = 1 ∨ e = 5 then 2 else if e = 3 then 1 else 0 := by
  have hr := C.radius_pos
  rw [dirCode_eq]
  simp only [Model.wa, Model.wb, Chain.model, C.sideWalk_n C.sideBeta]
  interval_cases e
  · exact dirOf_self _
  · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_one, C.sideWalk_vtx_two]
    grind [dirOf_gt]
  · exact dirOf_self _
  · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_three, C.sideWalk_vtx_four]
    grind [dirOf_lt]
  · exact dirOf_self _
  · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_five, show (C.sideWalk C.sideBeta).vtx 6 = C.top by
        rwd [show 6 = 0 + 6 from rfl, C.sideWalk_vtx_tour, C.sideTour_zero], show C.slitTop.2 = C.radius from rfl]
    exact dirOf_gt C.top_snd_lt_radius

/-- The closing edge goes up the slit. -/
theorem chain_dirCode_last : dirCode C.model (2 * C.m + 6) = 1 := by
  rw [dirCode_eq]
  simp only [Model.wa, Model.wb, Chain.model]
  rw [C.sideWalk_vtx_wrap, C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m]
  exact dirOf_lt C.top_snd_lt_radius

/-- The walk vertices of a tour edge. -/
theorem chain_dirCode_tour (hi : i < 2 * C.m) :
    dirCode C.model (i + 6) =
      dirOf (C.vertex (C.sideIdx C.sideBeta i)).2 (C.vertex (C.sideIdx C.sideBeta (i + 1))).2 := by
  rw [dirCode_eq]
  simp_wa
  rfl

/-- The tour position of step `i`, by one conditional subtraction. -/
theorem tour_mod (hS : S ≤ 2 * m) (hi : i < 2 * m) :
    (S + i) % (2 * m) = if i < 2 * m - S then S + i else i - (2 * m - S) := by
  split_ifs with h
  · exact auto Nat.mod_eq_of_lt
  · rw_auto_3
    omega

/-- The tour vertex index by one comparison. -/
theorem sideE_eq (m j : ℕ) : sideE m j = if m < j then 2 * m - j else j := by
  grind

/-- **The chain vertices at the ends of tour edge `i`**. -/
theorem sideIdx_pair (i : ℕ) :
    C.sideIdx C.sideBeta i = sideE C.m ((C.sideS C.sideBeta + i) % (2 * C.m)) ∧
      C.sideIdx C.sideBeta (i + 1) = sideE C.m ((C.sideS C.sideBeta + i) % (2 * C.m) + 1) :=
  ⟨C.sideIdx_eq _ _, C.sideIdx_succ _ _⟩

/-- A vertex of the chain is the host point of index `(s + k) mod N`. -/
theorem chain_vertex_host {Q : Polygon} {H : Host} (hP : C.P = H.poly Q) (k : ℕ) {sp : SymPt}
    (hsp : (H.pts Q.n)[(C.s + k) % C.P.n]? = some sp) : C.vertex k = sp.eval Q := by
  grind [Chain.vertex, Polygon.n, Polygon.vtx, Chain.edgeIdx, Host.poly]

end walk

/-! ## The program -/

/-- Read the chain descriptor at `lr 0 + 1`: host handle (`lr 60`), start `s` (`lr 52`), edges
`m` (`lr 53`), top index `T` (`lr 54`), orientation bit (`lr 55`); constants `1 … 6`. -/
def chHead : Stmt := block [.constN 50032 1, .addN 50050 50000 50032, .loadN 50060 50050,
  .addN 50050 50050 50032, .loadN 50052 50050, .addN 50050 50050 50032, .loadN 50053 50050,
  .addN 50050 50050 50032, .loadN 50054 50050, .addN 50050 50050 50032, .loadN 50055 50050,
  .constN 50082 2, .constN 50083 3, .constN 50084 4, .constN 50085 5, .constN 50081 6]

/-- Set the direction code. -/
def setDir (v : ℕ) : Stmt := .instr (.constN 10502 v)

/-- The box and slit edges `0 … 5`. -/
def smallDir : Stmt :=
  .ifLtN 50002 50032 (setDir 0) (.ifLtN 50002 50082 (setDir 2) (.ifLtN 50002 50083 (setDir 0)
    (.ifLtN 50002 50084 (setDir 1) (.ifLtN 50002 50085 (setDir 0) (setDir 2)))))

/-- The chain vertex indices `k₁ = sideE m j` (`lr 78`), `k₂ = sideE m (j + 1)` (`lr 79`) of
tour edge `i = lr 56`, `j = (S + i) mod 2m`. -/
def chIdx : Stmt :=
  block [.addN 50058 50053 50053] ;;
    .ifLtN 50055 50032 (.instr (.subN 50059 50058 50054))
        (.ifLtN 50032 50055 (.instr (.subN 50059 50058 50054)) (.instr (.copyN 50059 50054))) ;;
      .instr (.subN 50089 50058 50059) ;;
        .ifLtN 50056 50089 (.instr (.addN 50077 50059 50056))
            (.instr (.subN 50077 50056 50089)) ;;
          .ifLtN 50053 50077 (.instr (.subN 50078 50058 50077))
              (.instr (.copyN 50078 50077)) ;;
            .instr (.addN 50090 50077 50032) ;;
              .ifLtN 50053 50090 (.instr (.subN 50079 50058 50090))
                (.instr (.copyN 50079 50090))

/-- The host point of index `(s + lr 91) mod N` (`N` in `lr 87`) into `lr 46 … lr 48`. -/
def hostPt : Stmt :=
  .instr (.addN 50071 50052 50091) ;;
    .ifLtN 50071 50087 .skip (.instr (.subN 50071 50071 50087)) ;; lookStmt

/-- A tour edge: the two host points, then the height comparison. -/
def chGeneral : Stmt :=
  chIdx ;; cntStmt ;; block [.copyN 50087 50063, .copyN 50091 50078] ;;
    hostPt ;; block [.copyN 50040 50046, .copyN 50041 50047, .copyN 50042 50048,
        .copyN 50091 50079] ;;
      hostPt ;; block [.copyN 50043 50046, .copyN 50044 50047, .copyN 50045 50048] ;;
        dirTail

/-- **The direction procedure of the chain model.** -/
def chainDir : Stmt :=
  chHead ;; .ifLtN 50002 50081 smallDir
    (block [.subN 50056 50002 50081, .subN 50057 50056 50053] ;;
      .ifLtN 50057 50053 chGeneral (setDir 1))

theorem wr_chainDir : wr Bdir chainDir = true := by decide

theorem wr_hostPt : wr Bhost hostPt = true := by decide

/-- The host point of index `(s + k) mod N`. -/
theorem hostPt_exec {P : Polygon} {W Hh s k : ℕ} {H : Host} {m : ℕ → ℕ} (c : Config)
    (E : HostEnv W Hh H.length m c) (hH : HostAt m Hh H) (hwf : HostWF P.n H) (hW : P.n ≤ W)
    (haW : Hh + 3 * H.length + 4 ≤ W) (hNW : 2 * (H.pts P.n).length ≤ W)
    (h52 : c.nreg 50052 = s) (h87 : c.nreg 50087 = (H.pts P.n).length) (h91 : c.nreg 50091 = k)
    (hs : s < (H.pts P.n).length) (hk : k < (H.pts P.n).length) :
    runs P W hostPt c (27 * H.length + 9) c', FrameB Bhost c c' ∧
      HostEnv W Hh H.length m c' ∧
      ∃ sp, (H.pts P.n)[(s + k) % (H.pts P.n).length]? = some sp ∧ c'.SymPtIn 50046 sp := by
  set N := (H.pts P.n).length
  have e₁ := auto Exec.addN (P := P) E.wb 50071 50052 50091
  obtain ⟨c₂, k₂, e₂, hk₂, h71, E₂⟩ : ∃ c₂ k₂, Exec P W
      (.ifLtN 50071 50087 .skip (.instr (.subN 50071 50071 50087)))
      { c with nreg := upd c.nreg 50071 (c.nreg 50052 + c.nreg 50091) } c₂ k₂ ∧ k₂ ≤ 3 ∧
      c₂.nreg 50071 = (s + k) % N ∧ HostEnv W Hh H.length m c₂ := by
    by_cases hlt : s + k < N
    · refine spec_ifLtN_true (by grind)
        (spec_skip e₁.wb_right ⟨by omega, by config_simp; rw [h52, h91, Nat.mod_eq_of_lt hlt], ?_⟩)
      exact ⟨e₁.wb_right, by exact E.h60, by exact E.h61,
        by exact E.h67, by exact E.h68, by exact E.h69,
        E.mem⟩
    · refine spec_ifLtN_false (by grind)
        (spec_instr (Exec.subN e₁.wb_right _ _ _) fun w₂ => ⟨by omega, ?_, ?_⟩)
      · config_simp
        rwd [h52, h91, h87, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
      · exact ⟨w₂, by exact E.h60, by exact E.h61,
          by exact E.h67, by exact E.h68, by exact E.h69,
          E.mem⟩
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, E₃, -, sp, hsp, hin⟩ := auto look_exec c₂ E₂ h71 hH hwf hW haW
    _ (auto Nat.mod_lt)
  exact ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, exec_frameB (e₁ ;; e₂ ;; e₃) wr_hostPt, E₃, sp, hsp, hin⟩

set_option hygiene false

local macro "refine_spec_ifLtN_true_7" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega)
      (spec_instr (auto Exec.subN) fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
    config_simp; rwd [q58, b54, hS, ite_eq_right]))

/-- **The chain vertex indices of tour edge `i`.** -/
theorem chIdx_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) {m T b i : ℕ}
    (h32 : c.nreg 50032 = 1) (h53 : c.nreg 50053 = m) (h54 : c.nreg 50054 = T)
    (h55 : c.nreg 50055 = b) (h56 : c.nreg 50056 = i) (hi : i < 2 * m) (hT : T ≤ m)
    (h2m : 2 * m ≤ W) :
    runs P W chIdx c 20 c',
      c'.nreg 50078 = sideE m (((if b = 1 then T else 2 * m - T) + i) % (2 * m)) ∧
      c'.nreg 50079 = sideE m (((if b = 1 then T else 2 * m - T) + i) % (2 * m) + 1) ∧
      FrameB (Bl [50058, 50059, 50089, 50077, 50078, 50090, 50079]) c c' := by
  set S := (if b = 1 then T else 2 * m - T) with hS
  have e₁ := auto Exec.addN (P := P) hw 50058 50053 50053
  set c₁ := { c with nreg := upd c.nreg 50058 (c.nreg 50053 + c.nreg 50053) } with hc₁
  have w₁ := e₁.wb_right
  have q58 : c₁.nreg 50058 = 2 * m := by grind
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 50055 50032
      (.instr (.subN 50059 50058 50054))
      (.ifLtN 50032 50055 (.instr (.subN 50059 50058 50054)) (.instr (.copyN 50059 50054)))) c₁ 5 c₂,
    c₂.nreg 50059 = S ∧ keeps c₂ c₁ [50059] := by
    have b32 : c₁.nreg 50032 = 1 := by grind
    have b55 : c₁.nreg 50055 = b := by grind
    have b54 : c₁.nreg 50054 = T := by grind
    by_cases h0 : b < 1
    · refine_spec_ifLtN_true_7
    · refine spec_ifLtN_false (by omega) ?_
      by_cases h2 : 1 < b
      · refine_spec_ifLtN_true_7
      · refine spec_ifLtN_false (by omega)
          (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
        config_simp; rwd [b54, hS, ite_eq_left]
  have_e₃_2
  have t56 : c₃.nreg 50056 = i := by grind
  have t59 : c₃.nreg 50059 = S := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, j4, r₄⟩ : runs P W (.ifLtN 50056 50089
      (.instr (.addN 50077 50059 50056)) (.instr (.subN 50077 50056 50089))) c₃ 3 c₄,
    c₄.nreg 50077 = (S + i) % (2 * m) ∧ keeps c₄ c₃ [50077] := by
    rw [auto tour_mod]
    by_cases hc : i < 2 * m - S
    · refine spec_ifLtN_true (by omega) (spec_instr (auto Exec.addN e₃.wb_right) fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
      config_simp; rw [t59, t56, ite_eq_left hc]
    · refine_spec_ifLtN_false_4
      config_simp; rw [t89, t56, ite_eq_right hc]
  set j := (S + i) % (2 * m) with hj
  have hjm : j < 2 * m := auto Nat.mod_lt
  have u53 : c₄.nreg 50053 = m := by
    grind
  have u58 : c₄.nreg 50058 = 2 * m := by
    grind
  have u32 : c₄.nreg 50032 = 1 := by
    grind
  -- `k₁`
  obtain ⟨c₅, k₅, e₅, hk₅, k78, r₅⟩ : runs P W (.ifLtN 50053 50077
      (.instr (.subN 50078 50058 50077)) (.instr (.copyN 50078 50077))) c₄ 3 c₅,
    c₅.nreg 50078 = sideE m j ∧ keeps c₅ c₄ [50078] := by
    rw [sideE_eq]
    by_cases hc : m < j
    · refine_spec_ifLtN_true_5
      config_simp; rw [u58, j4, ite_eq_left hc]
    · refine_spec_ifLtN_false_3
  have e₆ := Exec.addN (P := P) e₅.wb_right 50090 50077 50032
    (by rw [auto r₅, auto r₅, j4, u32]; omega)
  set c₆ := { c₅ with nreg := upd c₅.nreg 50090 (c₅.nreg 50077 + c₅.nreg 50032) }
    with hc₆
  have v90 : c₆.nreg 50090 = j + 1 := by
    rw [hc₆]; config_simp; rwd [r₅, r₅, j4, u32]
  have v : keeps c₆ c₅ [50090] := fun r hr => by rw [hc₆]; simp [hr]
  have v53 : c₆.nreg 50053 = m := by rwd [v, r₅, u53]
  obtain ⟨c₇, k₇, e₇, hk₇, k79, r₇⟩ : runs P W (.ifLtN 50053 50090
      (.instr (.subN 50079 50058 50090)) (.instr (.copyN 50079 50090))) c₆ 3 c₇,
    c₇.nreg 50079 = sideE m (j + 1) ∧ keeps c₇ c₆ [50079] := by
    rw [sideE_eq]
    by_cases hc : m < j + 1
    · refine spec_ifLtN_true (by rwa [v53, v90]) (spec_instr (Exec.subN e₆.wb_right _ _ _)
        fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
      config_simp; rw [show c₆.nreg 50058 = 2 * m by rwd [v, r₅, u58], v90, ite_eq_left hc]
    · refine spec_ifLtN_false (by rwa [v53, v90]) (spec_instr (Exec.copyN e₆.wb_right _ _)
        fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
      config_simp; rw [v90, ite_eq_right hc]
  refine ⟨c₇, _, (e₁ ;; .skip w₁) ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by omega, by rwd [r₇, v, k78], k79,
    auto exec_frameB ((e₁ ;; .skip w₁) ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇)⟩

/-- The box and slit edges. -/
theorem smallDir_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    (h32 : c.nreg 50032 = 1) (h82 : c.nreg 50082 = 2) (h83 : c.nreg 50083 = 3)
    (h84 : c.nreg 50084 = 4) (h85 : c.nreg 50085 = 5) (he : c.nreg 50002 < 6) :
    runs P W smallDir c 12 c', c'.nreg 10502 = (if c.nreg 50002 = 1 ∨ c.nreg 50002 = 5 then 2
        else if c.nreg 50002 = 3 then 1 else 0) := by
  unfold smallDir setDir
  set e := c.nreg 50002 with he'
  have fin : ∀ v, v ≤ 2 → ∀ k : ℕ, k ≤ 10 → (if e = 1 ∨ e = 5 then 2 else if e = 3 then 1 else 0) = v →
      ∃ c' k', Exec P W (.instr (.constN 10502 v)) c c' k' ∧ k' + k ≤ 12 ∧
        c'.nreg 10502 = (if e = 1 ∨ e = 5 then 2 else if e = 3 then 1 else 0) :=
    fun v hv k hk hval => ⟨_, 1, auto Exec.constN, by grind⟩
  by_cases t0 : e < 1
  · obtain ⟨c', k', ex, hk, hr⟩ := auto fin 0 _ 1
    exact ⟨c', k' + 1, auto .ifLtN_true, by omega, hr⟩
  by_cases t1 : e < 2
  · obtain ⟨c', k', ex, hk, hr⟩ := auto fin 2 _ 3
    exact ⟨c', k' + 1 + 2, auto .ifLtN_false _
      (auto .ifLtN_true), by omega, hr⟩
  by_cases t2 : e < 3
  · obtain ⟨c', k', ex, hk, hr⟩ := auto fin 0 _ 5
    exact ⟨c', k' + 1 + 2 + 2, auto .ifLtN_false _
      (auto .ifLtN_false _ (auto .ifLtN_true)),
      by omega, hr⟩
  by_cases t3 : e < 4
  · obtain ⟨c', k', ex, hk, hr⟩ := auto fin 1 _ 7
    exact ⟨c', k' + 1 + 2 + 2 + 2, auto .ifLtN_false _
      (auto .ifLtN_false _ (auto .ifLtN_false _
        (auto .ifLtN_true))), by omega, hr⟩
  by_cases t4 : e < 5
  · obtain ⟨c', k', ex, hk, hr⟩ := auto fin 0 _ 9
    exact ⟨c', k' + 1 + 2 + 2 + 2 + 2, auto .ifLtN_false _
      (auto .ifLtN_false _ (auto .ifLtN_false _
        (auto .ifLtN_false _ (auto .ifLtN_true)))),
      by omega, hr⟩
  · obtain ⟨c', k', ex, hk, hr⟩ := auto fin 2 _ 10
    exact ⟨c', k' + 2 + 2 + 2 + 2 + 2, auto .ifLtN_false _
      (auto .ifLtN_false _ (auto .ifLtN_false _
        (auto .ifLtN_false _ (auto .ifLtN_false)))),
      by omega, hr⟩

/-- **A tour edge**: the two host points and their height comparison. -/
theorem chGeneral_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) {H : Host} {Hh s m T b i : ℕ} (hH : HostAt c.nmem Hh H)
    (hwf : HostWF P.n H) (haW : Hh + 3 * H.length + 4 ≤ W)
    (hNW : 2 * (H.pts P.n).length ≤ W) (hs : s < (H.pts P.n).length)
    (hmN : m < (H.pts P.n).length) (hT : T ≤ m) (hi : i < 2 * m)
    (h32 : c.nreg 50032 = 1) (h60 : c.nreg 50060 = Hh) (h52 : c.nreg 50052 = s)
    (h53 : c.nreg 50053 = m) (h54 : c.nreg 50054 = T) (h55 : c.nreg 50055 = b)
    (h56 : c.nreg 50056 = i) :
    runs P W chGeneral c (70 * H.length + 560) c', ∃ sp₁ sp₂,
        (H.pts P.n)[(s + sideE m (((if b = 1 then T else 2 * m - T) + i) % (2 * m))) %
          (H.pts P.n).length]? = some sp₁ ∧
        (H.pts P.n)[(s + sideE m (((if b = 1 then T else 2 * m - T) + i) % (2 * m) + 1)) %
          (H.pts P.n).length]? = some sp₂ ∧
        c'.nreg 10502 = dirOf (sp₁.eval P.sheared).2 (sp₂.eval P.sheared).2 := by
  set N := (H.pts P.n).length with hNdef
  have_hLt
  have_hk1
  -- the count
  obtain_c₂
  obtain_c₄
  obtain ⟨c₈, k₈, e₈, hk₈, -, d₈⟩ := dirTail_exec hG hW c₇ e₇.wb_right (hLt _ (List.mem_of_getElem? hsp₁)) (hLt _ (List.mem_of_getElem? hsp₂)) a₇ b₇
  refine ⟨c₈, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, ?_,
    sp₁, sp₂, hsp₁, hsp₂, d₈⟩
  omega

/-- **The direction procedure of the chain model** (at most `70 |H| + 600` steps). -/
theorem chainDir_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) {H : Host} {C : Chain}
    (hC : ChainDescAt c.nmem (c.nreg 50000 + 1) P.sheared H C)
    (hDW : c.nreg 50000 + 6 ≤ W) (hHW : c.nmem (c.nreg 50000 + 1) + 3 * H.length + 4 ≤ W)
    (hwf : HostWF P.n H) (hs : C.s < C.P.n) (hNW : 2 * C.P.n ≤ W)
    (he : c.nreg 50002 < 2 * C.m + 7) :
    runs P W chainDir c (70 * H.length + 600) c', FrameB Bdir c c' ∧
      c'.nreg 10502 = dirCode C.model (c.nreg 50002) := by
  set D := c.nreg 50000 with hD
  set e := c.nreg 50002 with he'
  obtain ⟨hHost, hP, hs', hm', hT', hb'⟩ := hC
  have_hQn
  have hNlen : C.P.n = (H.pts P.n).length := by
    grind [Polygon.n, Host.poly]
  have hmN := C.m_lt
  have hT := C.topIdx_le
  have hm1 := C.one_le
  -- the header
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W chHead c 16 c₁,
    (c₁.nreg 50032 = 1 ∧ c₁.nreg 50060 = c.nmem (D + 1) ∧ c₁.nreg 50052 = C.s ∧
        c₁.nreg 50053 = C.m ∧ c₁.nreg 50054 = C.topIdx ∧ c₁.nreg 50055 = c.nmem (D + 5) ∧
        c₁.nreg 50081 = 6 ∧ c₁.nreg 50082 = 2 ∧ c₁.nreg 50083 = 3 ∧ c₁.nreg 50084 = 4 ∧
        c₁.nreg 50085 = 5 ∧ c₁.nreg 50002 = e ∧ c₁.nmem = c.nmem) := by
    exec_block <;> config_simp <;> grind
  obtain ⟨q32, q60, q52, q53, q54, q55, q81, q82, q83, q84, q85, q02⟩ := q
  have w₁ := e₁.wb_right
  by_cases hsm : e < 6
  · obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto smallDir_exec (P := P) c₁
    refine ⟨c₂, _, e₁ ;; auto .ifLtN_true, by omega, exec_frameB (e₁ ;; auto .ifLtN_true) wr_chainDir, ?_⟩
    grind [chain_dirCode_small]
  -- the tour and the closing edge
  obtain_c₂_4
  have p53 : c₂.nreg 50053 = C.m := by grind
  by_cases hg : e - 6 - C.m < C.m
  · obtain ⟨c₃, k₃, e₃, hk₃, sp₁, sp₂, hsp₁, hsp₂, d₃⟩ := auto chGeneral_exec hG hW c₂ e₂.wb_right
      (by
        have f₂ := auto exec_frameB e₂ (B := Bl [50056, 50057])
        grind) hwf hHW _ (by rw [← hNlen]; exact hs)
      _ hT _ _
      _ (by rw [auto r₂, q52]) p53
      _ (by rw [auto r₂, q55]) q56
    have ex : Exec P W chainDir c c₃ (k₁ + (k₂ + (k₃ + 1) + 2)) :=
      e₁ ;; auto .ifLtN_false _
        (e₂ ;; auto .ifLtN_true)
    refine ⟨c₃, _, ex, by omega, exec_frameB ex wr_chainDir, ?_⟩
    rw_d₃
    have hS : (if c.nmem (D + 5) = 1 then C.topIdx else 2 * C.m - C.topIdx) =
        C.sideS C.sideBeta := by
      unfold Chain.sideS
      by_cases hb : C.sideBeta = true
      · rw [ite_eq_left (hb'.2 hb), ite_eq_left hb]
      · rw [ite_eq_right (mt hb'.1 hb), ite_eq_right hb]
    rw_hS
    rw [chain_vertex_host C hP _ (by rw [hQn]; exact hsp₁),
      chain_vertex_host C hP _ (by rw [hQn]; exact hsp₂)]
  · have hlast : e = 2 * C.m + 6 := by omega
    have ex : Exec P W chainDir c { c₂ with nreg := upd c₂.nreg 10502 1 } (k₁ + (k₂ + (1 + 2) + 2)) :=
      e₁ ;; auto .ifLtN_false _
        (e₂ ;; auto .ifLtN_false _ (auto Exec.constN e₂.wb_right))
    refine ⟨_, _, ex, by omega, exec_frameB ex wr_chainDir, ?_⟩
    grind [chain_dirCode_last]
