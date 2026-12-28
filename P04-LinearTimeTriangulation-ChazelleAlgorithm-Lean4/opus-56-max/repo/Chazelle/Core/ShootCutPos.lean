module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutKey

/-!
# WP-G, part 25: the symbolic point of a walk vertex

`vtxPt_exec`: for a walk vertex `v` of the double boundary (`6 ≤ v ≤ 2m + 6`), `vtxPt` leaves in
`150045 …` the symbolic point of its host point, whose point is the walk vertex.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK NFLoc
open Chazelle.Chain (sideE)

@[expose] public section

variable {B E v MD p j h₁ h₂ : ℕ}

/-- The registers written by `vtxPt`. -/
def Bvp : ℕ → Bool := Bl [150045, 150046, 150047, 150060, 150061, 150062, 150063, 150064,
  150065, 150066, 150067, 150068, 150069, 150073, 150074, 150075, 150077, 150078, 150079]

attribute [grind =] Bvp

theorem wr_vtxPt : wr Bvp vtxPt = true := by decide

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

/-- A chain descriptor depends only on the memory below its end. -/
theorem chainDesc_agree' {m m' : ℕ → ℕ} {Q : Polygon} {H : Host} {C : Chain}
    (h : ChainDescAt m B Q H C) (hB : B + 5 ≤ E) (hH : m B + 3 * H.length + 4 ≤ E)
    (hm : sameBelow E m' m) : ChainDescAt m' B Q H C := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, by grind⟩
  rwd [hm]
  exact auto hostAt_agree'

/-- **The symbolic point of a walk vertex** of the double boundary. -/
theorem vtxPt_exec (S : SEnv O P C H Hh h γ m₀ A₀ W) (d : Config) (hw : WordsBounded W d)
    (hm : sameBelow A₀ d.nmem m₀) (R : ChainRegs C (H.pts P.n).length Hh d)
    (h27 : d.nreg 150027 = P.n) (h92 : d.nreg 150092 = 2) (h44 : d.nreg 150044 = v)
    (hv6 : 6 ≤ v) (hv : v ≤ 2 * C.m + 6) :
    ∃ d' k sp, Exec P W vtxPt d d' k ∧ k ≤ 22 * H.length + 40 ∧ FrameB Bvp d d' ∧
      d'.SymPtIn 150045 sp ∧ sp.Lt P.n ∧ sp.eval P.sheared = C.model.W.vtx v := by
  have hQn := S.hQn
  have hN := S.hN
  have hNn := S.hNn
  have_hWn
  have hmN := C.m_lt
  have hsN := S.hs
  rw [hN] at hmN hsN
  have hHA := S.hHA
  have hAW := S.hAW
  have hH' : HostAt d.nmem Hh H := auto hostAt_agree' S.hH
  obtain ⟨d₁, k₁, ex₁, hk₁, fr₁, o60, o61, o62, o63, o63', o64, found⟩ :=
    auto locV_exec (P := P) (W := W) (v := v) d hw rfl
  obtain ⟨hr, hp1, hp2, h66, h67⟩ := found
  set r := d₁.nreg 150065 with hrdef
  set u := d₁.nreg 150064 with hudef
  have g₁ : agreesOn x d₁ d, (x < 150060 ∨ 150080 ≤ x) := fun x hx =>
    fr₁.1 x (bloc_false hx)
  have hlo : Hh + 3 + 3 * r < A₀ := by omega
  have e67 : d₁.nreg 150067 = m₀ (Hh + 1 + 3 * r) := by grind
  have e68 : d₁.nreg 150068 = m₀ (Hh + 2 + 3 * r) := by grind
  have e69 : d₁.nreg 150069 = m₀ (Hh + 3 + 3 * r) := by grind
  obtain ⟨hit, hc2⟩ := NFLoc.hostAt_item S.hH hr
  have hsucc := NFLoc.preLen_succ P.n H hr
  have hwf := S.hwf _ (List.getElem_mem hr)
  -- the walk vertex is the host point
  have hwalk : ∀ sp, (H.pts P.n)[u]? = some sp → sp.eval P.sheared = C.model.W.vtx v := by
    intro sp hsp
    have := auto walk_vtx C (v - 6)
    rw [show v - 6 + 6 = v by omega] at this
    rw [this]
    refine (NFLoc.chain_vertex_host C S.hP _ ?_).symm
    grind [tJ]
  have hpts : (H.pts P.n)[u]? = (H[r].pts P.n)[u - NFLoc.preLen P.n H r]? :=
    auto NFLoc.pts_getElem? P.n H
  have w₁ := ex₁.wb_right
  have b91 : d₁.nreg 150091 = 1 := by rw [auto g₁, R.h91]
  have b92 : d₁.nreg 150092 = 2 := by grind
  have b27 : d₁.nreg 150027 = P.n := by grind
  have fin : ∀ (d₂ : Config) (k₂ : ℕ) (sp : SymPt), Exec P W (.ifLtN 150067 150091
      (.instr (.addN 150075 150068 150066) ;;
        .ifLtN 150075 150027 (.instr (.copyN 150046 150075))
            (.instr (.subN 150046 150075 150027)) ;;
          .instr (.constN 150045 0))
      (.ifLtN 150067 150092 (block [.constN 150045 0, .copyN 150046 150068])
        (block [.constN 150045 1, .copyN 150046 150068, .copyN 150047 150069]))) d₁ d₂ k₂ →
      k₂ ≤ 8 → d₂.SymPtIn 150045 sp → sp.Lt P.n → (H.pts P.n)[u]? = some sp →
      ∃ d' k sp, Exec P W vtxPt d d' k ∧ k ≤ 22 * H.length + 40 ∧ FrameB Bvp d d' ∧
        d'.SymPtIn 150045 sp ∧ sp.Lt P.n ∧ sp.eval P.sheared = C.model.W.vtx v := by
    intro d₂ k₂ sp ex₂ hk₂ hin hlt hsp
    exact ⟨d₂, _, sp, by unfold vtxPt; exact ex₁ ;; ex₂, by omega, exec_frameB (by unfold vtxPt; exact ex₁ ;; ex₂) wr_vtxPt, hin, hlt, hwalk sp hsp⟩
  by_cases hc0 : d₁.nreg 150067 < d₁.nreg 150091
  · -- a run
    have hk0 : m₀ (Hh + 1 + 3 * r) = 0 := by omega
    set a := m₀ (Hh + 2 + 3 * r)
    set ℓ := m₀ (Hh + 3 + 3 * r)
    rw [show H[r] = .run a ℓ by grind [itemOf]] at hwf hsucc hpts
    simp only [NFLoc.itemCnt] at hsucc
    obtain ⟨ha⟩ := hwf
    set t := u - NFLoc.preLen P.n H r
    obtain ⟨d₂, k₂, ex₂, hk₂, o45, o46⟩ : ∃ d₂ k₂, Exec P W
        (.instr (.addN 150075 150068 150066) ;;
          .ifLtN 150075 150027 (.instr (.copyN 150046 150075))
              (.instr (.subN 150046 150075 150027)) ;;
            .instr (.constN 150045 0)) d₁ d₂ k₂ ∧ k₂ ≤ 5 ∧
        d₂.nreg 150045 = 0 ∧ d₂.nreg 150046 = (a + t) % P.n := by
      refine spec_seq (spec_instr (auto Exec.addN) fun w' => ?_)
      by_cases hlt : a + t < P.n
      · refine spec_seq (spec_ifLtN_true (by grind)
          (spec_instr (auto Exec.copyN) fun w'' => ?_))
        refine spec_instr (auto Exec.constN) fun _ => ⟨by omega, by config_simp, ?_⟩
        config_simp; rw [e68, h66, Nat.mod_eq_of_lt hlt]
      · refine spec_seq (spec_ifLtN_false (by grind)
          (spec_instr (auto Exec.subN) fun w'' => ?_))
        refine spec_instr (auto Exec.constN) fun _ => ⟨by omega, by config_simp, ?_⟩
        config_simp
        rw [e68, h66, b27, auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]
    exact auto fin d₂ (k₂ + 1) (.vtx ((a + t) % P.n)) (.ifLtN_true hc0 ex₂) _ ⟨o45, o46⟩
      (auto Nat.mod_lt) (by rw [hpts, auto NFLoc.run_pts_getElem?])
  · have hk1 : 1 ≤ m₀ (Hh + 1 + 3 * r) := by omega
    rcases hH : H[r] with ⟨a, ℓ⟩ | x
    · exfalso; rw [hit] at hH; unfold NFLoc.itemOf at hH; rw [auto ite_eq_right] at hH
      split_ifs at hH
    rw [hH] at hwf hsucc hpts
    simp only [NFLoc.itemCnt] at hsucc
    have ht0 : u - NFLoc.preLen P.n H r = 0 := by omega
    rw [ht0] at hpts
    have hsp : (H.pts P.n)[u]? = some x := by rw [hpts]; rfl
    by_cases hc1 : d₁.nreg 150067 < d₁.nreg 150092
    · have hx : x = .vtx (m₀ (Hh + 2 + 3 * r)) := by
        rw [hit] at hH; unfold NFLoc.itemOf at hH
        rw [auto ite_eq_right, auto ite_eq_left] at hH
        grind
      obtain ⟨d₂, k₂, ex₂, hk₂, o45, o46⟩ : runsEq P W (block [.constN 150045 0, .copyN 150046 150068]) d₁ 2 d₂,
        d₂.nreg 150045 = 0 ∧ d₂.nreg 150046 = m₀ (Hh + 2 + 3 * r) := by
        exec_block <;> grind
      rw [hx] at hsp hwf
      exact auto fin d₂ _ (.vtx (m₀ (Hh + 2 + 3 * r))) (.ifLtN_false hc0 (.ifLtN_true hc1 ex₂))
        _ ⟨o45, o46⟩
    · have hx : x = .onEdge (m₀ (Hh + 2 + 3 * r)) (m₀ (Hh + 3 + 3 * r)) := by
        rw [hit] at hH; unfold NFLoc.itemOf at hH
        grind
      obtain ⟨d₂, k₂, ex₂, hk₂, o45, o46, o47⟩ : runsEq P W (block [.constN 150045 1, .copyN 150046 150068, .copyN 150047 150069]) d₁ 3 d₂,
        d₂.nreg 150045 = 1 ∧ d₂.nreg 150046 = m₀ (Hh + 2 + 3 * r) ∧
          d₂.nreg 150047 = m₀ (Hh + 3 + 3 * r) := by
        exec_block <;> grind
      rw [hx] at hsp hwf
      exact auto fin d₂ _ (.onEdge (m₀ (Hh + 2 + 3 * r)) (m₀ (Hh + 3 + 3 * r)))
        (.ifLtN_false hc0 (.ifLtN_false hc1 ex₂)) _ ⟨o45, o46, o47⟩

theorem wr_posP : wr Scr posP = true := by decide

theorem wr_keyLess : wr Scr keyLess = true := by decide

/-- **The direction code of a walk edge** into `150059`. -/
theorem dirP_exec (S : SEnv O P C H Hh h γ m₀ A₀ W) (hD : ChainDescAt m₀ (MD + 1) P.sheared H C)
    (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh) (d : Config) (hw : WordsBounded W d)
    (hm : sameBelow A₀ d.nmem m₀) (h00 : d.nreg 150000 = MD)
    (h49 : d.nreg 150049 = p) (hp : p < 2 * C.m + 7) :
    runs P W dirP d (70 * H.length + 610) d',
      d'.nreg 150059 = NFLoc.dirOf (C.model.wa p).2 (C.model.wb p).2 ∧
      (agreesOn r d' d, (r < 150059 ∨ 150060 ≤ r) → Bdir r = false → r ≠ 50000 → r ≠ 50002) ∧ d'.nmem = d.nmem := by
  have_hWn
  have hN := S.hN
  have hNn := S.hNn
  obtain ⟨d₁, k₁, e₁, hk₁, o0, o2, r₁, m₁⟩ : runsEq P W (block [.copyN 50000 150000, .copyN 50002 150049]) d 2 d₁,
    d₁.nreg 50000 = MD ∧ d₁.nreg 50002 = p ∧
      keeps d₁ d [50000, 50002] ∧ d₁.nmem = d.nmem := by
    exec_block
    grind
  obtain ⟨d₂, k₂, e₂, hk₂⟩ := auto NFLoc.chainDir_exec S.hG _ d₁ e₁.wb_right
    (by
      rw [o0, m₁]
      exact chainDesc_agree' hD (by omega) (by rw [hHh]; exact le_trans S.hHA le_rfl)
        (by omega)) (by rw [o0]; have := S.hAW; omega)
    (by rwd [o0, m₁, hm, hHh]; have := S.hHA; have := S.hAW; omega) S.hwf S.hs
  refine ⟨_, k₁ + (k₂ + 1), e₁ ;; e₂ ;; Exec.copyN e₂.wb_right 150059 10502, by omega, ?_,
    by grind, ?_⟩
  all_goals grind [NFLoc.dirOf, WalkKey.dirCode]

theorem dirOf_eq_zero {a b : ℝ} : NFLoc.dirOf a b = 0 ↔ a = b := by
  grind [NFLoc.dirOf]

section
variable (S : SEnv O P C H Hh h γ m₀ A₀ W) (hD : ChainDescAt m₀ (MD + 1) P.sheared H C)
  (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh) (d : Config) (hw : WordsBounded W d)
  (hm : sameBelow A₀ d.nmem m₀)
include S hD hMD hHh hw hm

/-- **Is the parameter of the position `⟨p, j + 1⟩` positive?** (`6 ≤ p ≤ 2m + 6`): `150089`
is `1` iff the walk edge is not horizontal and the height of `Q.vtx j` differs from the height of
the start of the edge. -/
theorem posP_exec
    (R : ChainRegs C (H.pts P.n).length Hh d) (h00 : d.nreg 150000 = MD)
    (h27 : d.nreg 150027 = P.n) (h90 : d.nreg 150090 = 0) (h92 : d.nreg 150092 = 2)
    (h49 : d.nreg 150049 = p) (h76 : d.nreg 150076 = j) (hp6 : 6 ≤ p) (hp : p ≤ 2 * C.m + 6)
    (hj : j < P.n) :
    runs P W posP d (100 * H.length + 2000) d', FrameB Scr d d' ∧
      (d'.nreg 150089 = 1 ↔ ((C.model.wa p).2 ≠ (C.model.wb p).2 ∧
        (C.model.W.vtx p).2 ≠ (P.sheared.vtx j).2)) ∧ d'.nreg 150089 ≤ 1 := by
  have_hWn
  obtain ⟨d₁, k₁, ex₁, hk₁, o59, r₁⟩ := auto dirP_exec S hD hMD hHh d
  have g₁ : agreesOn r d₁ d, 150000 ≤ r → r < 150100 → r ≠ 150059 :=
    by grind
  by_cases h59 : d₁.nreg 150059 < d₁.nreg 150091
  · have hz : NFLoc.dirOf (C.model.wa p).2 (C.model.wb p).2 = 0 := by
      rw [auto g₁ 150091, R.h91, o59] at h59; omega
    refine (fun d' k ex hk h1 h2 => ⟨d', k, ex, hk, exec_frameB ex wr_posP, h1, h2⟩) _ _ (by exact ex₁ ;; .ifLtN_true h59 (auto Exec.constN ex₁.wb_right 150089 0)) (by omega) ?_
      (by grind)
    grind [dirOf_eq_zero]
  · have hnz : NFLoc.dirOf (C.model.wa p).2 (C.model.wb p).2 ≠ 0 := by
      rw [auto g₁ 150091, R.h91, o59] at h59; omega
    rw [Ne, dirOf_eq_zero] at hnz
    have e₂ := Exec.copyN (P := P) ex₁.wb_right 150044 150049
    set d₂ := ({ d₁ with nreg := upd d₁.nreg 150044 (d₁.nreg 150049) }) with hd₂
    have g₂ : agreesOn r d₂ d, 150000 ≤ r → r < 150100 → r ≠ 150059 → r ≠ 150044 :=
      by grind
    obtain ⟨d₃, k₃, sp, ex₃, hk₃, fr₃, in₃, lt₃, ev₃⟩ := auto vtxPt_exec S d₂ e₂.wb_right
      _ (R.of_frame fun r hr => g₂ r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega))
      _
      _
      _ hp6 hp
    have b76 : d₃.nreg 150076 = j := by
      rwd [fr₃.1, g₂, h76]
    have b90 : d₃.nreg 150090 = 0 := by
      rwd [fr₃.1, g₂, h90]
    obtain ⟨d₄, k₄, ex₄, hk₄, a₄, b₄, r₄⟩ : runsEq P W (block [.copyN 50040 150045, .copyN 50041 150046, .copyN 50042 150047, .constN 50043 0,
          .copyN 50044 150076]) d₃ 5 d₄,
      d₄.SymPtIn 50040 sp ∧
        d₄.SymPtIn 50043 (.vtx j) ∧ d₄.nreg 150090 = 0 := by
      have w₃ := ex₃.wb_right
      exec_block
      all_goals first | omega | skip
      exact ⟨rfl, NFLoc.symPtIn_copy in₃ (by config_simp) (by config_simp) (by config_simp),
        ⟨by config_simp, by grind⟩, by grind⟩
    obtain ⟨d₅, k₅, ex₅, hk₅⟩ := auto NFLoc.dirTail_exec S.hG _ d₄
      ex₄.wb_right lt₃ (show (SymPt.vtx j).Lt P.n from hj)
    have e₆ := Exec.copyN (P := P) ex₅.wb_right 150089 10502
    set d₆ := ({ d₅ with nreg := upd d₅.nreg 150089 (d₅.nreg 10502) }) with hd₆
    have o89 : d₆.nreg 150089 = NFLoc.dirOf (C.model.W.vtx p).2 (P.sheared.vtx j).2 := by
      grind [SymPt.eval]
    have ex_pre : ∀ d₇ k₇, Exec P W
        (.ifLtN 150090 150089 (.instr (.constN 150089 1)) .skip) d₆ d₇ k₇ →
        Exec P W posP d d₇ (k₁ + (1 + (k₃ + ((k₄ + (k₅ + 1)) + k₇)) + 2)) := by
      intro d₇ k₇ e₇
      exact ex₁ ;; .ifLtN_false h59 (e₂ ;; ex₃ ;; (ex₄ ;; ex₅ ;; e₆) ;; e₇)
    by_cases hy : (C.model.W.vtx p).2 = (P.sheared.vtx j).2
    · have hz : d₆.nreg 150089 = 0 := by grind [NFLoc.dirOf]
      refine (fun d' k ex hk h1 h2 => ⟨d', k, ex, hk, exec_frameB ex wr_posP, h1, h2⟩) d₆ _ (ex_pre d₆ 2 (auto .ifLtN_false _ (.skip e₆.wb_right))) (by omega)
        ?_ (by omega)
      grind
    · refine (fun d' k ex hk h1 h2 => ⟨d', k, ex, hk, exec_frameB ex wr_posP, h1, h2⟩) _ _ (ex_pre _ 2 (.ifLtN_true (by grind [dirOf_eq_zero]) (auto Exec.constN e₆.wb_right 150089 1))) (by omega) ?_
        (by grind)
      grind

/-- **Is the start before the end** (both on the walk edge `p`, height codes `h₁, h₂ ≥ 1`)?
`150089` is `1` iff the edge is not horizontal and the heights of `Q.vtx (h₁ - 1)` and
`Q.vtx (h₂ - 1)` are in the order of the edge. -/
theorem keyLess_exec
    (h00 : d.nreg 150000 = MD) (h91 : d.nreg 150091 = 1)
    (h49 : d.nreg 150049 = p) (h02 : d.nreg 150002 = h₁) (h04 : d.nreg 150004 = h₂)
    (hp : p < 2 * C.m + 7) (hh₁ : 1 ≤ h₁) (hh₁' : h₁ ≤ P.n) (hh₂ : 1 ≤ h₂) (hh₂' : h₂ ≤ P.n) :
    runs P W keyLess d (100 * H.length + 2000) d', FrameB Scr d d' ∧
      (d'.nreg 150089 = 1 ↔ ((C.model.wa p).2 ≠ (C.model.wb p).2 ∧
        NFLoc.dirOf (P.sheared.vtx (h₁ - 1)).2 (P.sheared.vtx (h₂ - 1)).2 =
          NFLoc.dirOf (C.model.wa p).2 (C.model.wb p).2)) ∧
      d'.nreg 150089 ≤ 1 := by
  have_hWn
  obtain ⟨d₁, k₁, ex₁, hk₁⟩ := auto dirP_exec S hD hMD hHh d
  have w₁ := ex₁.wb_right
  set D := NFLoc.dirOf (C.model.wa p).2 (C.model.wb p).2 with hDdef
  have hfin : ∀ d' k, Exec P W keyLess d d' k → k ≤ 100 * H.length + 2000 →
      (d'.nreg 150089 = 1 ↔ ((C.model.wa p).2 ≠ (C.model.wb p).2 ∧
        NFLoc.dirOf (P.sheared.vtx (h₁ - 1)).2 (P.sheared.vtx (h₂ - 1)).2 = D)) →
      d'.nreg 150089 ≤ 1 →
      runs P W keyLess d (100 * H.length + 2000) d', FrameB Scr d d' ∧
        (d'.nreg 150089 = 1 ↔ ((C.model.wa p).2 ≠ (C.model.wb p).2 ∧
          NFLoc.dirOf (P.sheared.vtx (h₁ - 1)).2 (P.sheared.vtx (h₂ - 1)).2 = D)) ∧
        d'.nreg 150089 ≤ 1 :=
    fun d' k ex hk h1 h2 => ⟨d', k, ex, hk, exec_frameB ex wr_keyLess, h1, h2⟩
  by_cases h59 : d₁.nreg 150059 < d₁.nreg 150091
  · refine hfin _ _ (by exact ex₁ ;; .ifLtN_true h59 (auto Exec.constN w₁ 150089 0)) (by omega) ?_
      (by grind)
    grind [dirOf_eq_zero]
  · have hnz : D ≠ 0 := by grind
    have hnz' := hnz
    rw [hDdef, Ne, dirOf_eq_zero] at hnz'
    obtain ⟨d₂, k₂, ex₂, hk₂, a₂, b₂, c₂⟩ : runsEq P W (block [.constN 50040 0,
        .subN 50041 150002 150091, .constN 50043 0, .subN 50044 150004 150091]) d₁ 4 d₂,
      d₂.SymPtIn 50040 (.vtx (h₁ - 1)) ∧ d₂.SymPtIn 50043 (.vtx (h₂ - 1)) ∧
        d₂.nreg 150059 = D := by
      exec_block
      all_goals grind [Config.SymPtIn]
    obtain ⟨d₃, k₃, ex₃, hk₃, fr₃, o₃⟩ := auto NFLoc.dirTail_exec S.hG _ d₂
      ex₂.wb_right (show (SymPt.vtx (h₁ - 1)).Lt P.n from by show h₁ - 1 < P.n; omega)
      (show (SymPt.vtx (h₂ - 1)).Lt P.n from by show h₂ - 1 < P.n; omega)
    set E := NFLoc.dirOf (P.sheared.vtx (h₁ - 1)).2 (P.sheared.vtx (h₂ - 1)).2 with hE
    have o10 : d₃.nreg 10502 = E := o₃
    have pre : ∀ d₄ k₄, Exec P W (.ifLtN 10502 150059
        (.instr (.constN 150089 0)) (.ifLtN 150059 10502 (.instr (.constN 150089 0))
          (.instr (.constN 150089 1)))) d₃ d₄ k₄ →
        Exec P W keyLess d d₄ (k₁ + ((k₂ + (k₃ + k₄)) + 2)) := by
      intro d₄ k₄ e₄
      exact ex₁ ;; .ifLtN_false h59 (ex₂ ;; ex₃ ;; e₄)
    by_cases hlt : d₃.nreg 10502 < d₃.nreg 150059
    · refine hfin _ _ (pre _ _ (.ifLtN_true hlt (auto Exec.constN ex₃.wb_right 150089 0))) (by omega) ?_
        (by grind)
      grind
    · by_cases hgt : d₃.nreg 150059 < d₃.nreg 10502
      · refine hfin _ _ (pre _ _ (.ifLtN_false hlt (.ifLtN_true hgt (auto Exec.constN ex₃.wb_right 150089 0))))
          (by omega) ?_ (by grind)
        grind
      · refine hfin _ _ (pre _ _ (.ifLtN_false hlt (.ifLtN_false hgt (auto Exec.constN ex₃.wb_right 150089 1))))
          (by omega) ?_ (by grind)
        grind
