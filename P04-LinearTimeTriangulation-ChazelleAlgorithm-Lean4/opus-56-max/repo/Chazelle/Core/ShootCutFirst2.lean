module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutFirst

/-!
# WP-G, part 30: the first piece on the RAM

`first_exec`: from the start `s`, the piece to the first walk vertex `c₀ = c0Of m e₁` of the
main loop (`40 := c₀`), or, when the subarc is short (`Done`), the whole piece `[s, e]`
(`43 := 1`).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {emit : Stmt} {I : List Pc → Config → Prop} {K MD mode v : ℕ} {ps₀ ps : List Pc}
  {s e : WPos}

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

set_option hygiene false

local macro "have_hnd" : tactic => `(tactic| (
    have hnd : ¬ Done C.m s.edge e.edge := by
      grind
    obtain ⟨d', k, ex, hk, hI', h40, kp, mem⟩ := toNext hnd))

/-- **The first piece.** -/
theorem first_exec (S : SEnv O P C H Hh h γ m₀ A₀ W)
 (hE : EmitOK P W emit A₀ (PcOK P C m₀ h γ) I K)
 (d : Config) (hw : WordsBounded W d)
    (R : CoreRegs P C H Hh MD h γ mode s e m₀ d)
    (h38 : d.nreg 150038 = if s.edge ≤ 5 ∨ s.edge = 2 * C.m + 6 then 1 else 0)
    (h37 : d.nreg 150037 = uIx s.edge)
    (h39 : d.nreg 150039 = if e.edge ≤ 5 ∨ e.edge = 2 * C.m + 6 then 1 else 0)
    (h30 : d.nreg 150030 = uIx e.edge) (hI : I ps₀ d)
    (hs : C.model.ProperPos P.sheared P.n s) (he : C.model.ProperPos P.sheared P.n e)
    (hs1 : s.edge < 2 * C.m + 7) (he1 : e.edge < 2 * C.m + 7) :
    ∃ d' k p₁, Exec P W (first emit) d d' k ∧ k ≤ K + 20 ∧ I (ps₀ ++ [p₁]) d' ∧
      PcOK P C m₀ h γ p₁ ∧ p₁.s = s ∧
      (Done C.m s.edge e.edge → p₁.e = e ∧ d'.nreg 150043 = 1) ∧
      (¬ Done C.m s.edge e.edge → p₁.e = ⟨c0Of C.m s.edge, 0⟩ ∧
        d'.nreg 150040 = c0Of C.m s.edge ∧ d'.nreg 150043 = d.nreg 150043) ∧
      (agreesOn r d' d, Keep r → r ≠ 150040 → r ≠ 150043) ∧
      (sameBelow A₀ d'.nmem d.nmem) := by
  have_hWn
  have hm2 := S.hm2'
  have hm1 := C.one_le
  -- the trailing instructions
  have tc43 : ∀ d₂ : Config, WordsBounded W d₂ → (agreesOn r d₂ d, Keep r) →
      ∃ d₃, Exec P W (.instr (.constN 150043 1)) d₂ d₃ 1 ∧ FrameB Scr d₂ d₃ ∧
        d₃.nreg 150043 = 1 ∧ keeps d₃ d₂ [150043] ∧ d₃.nmem = d₂.nmem :=
    fun d₂ w₂ _ => ⟨_, auto Exec.constN w₂ 150043 1,
      by grind, by config_simp,
      by grind, rfl⟩
  have tc40 : ∀ (d₁ : Config), (agreesOn r d₁ d, Keep r) →
      ∀ d₂ : Config, WordsBounded W d₂ → (agreesOn r d₂ d₁, Keep r) →
      ∃ d₃, Exec P W (.instr (.addN 150040 150001 150091)) d₂ d₃ 1 ∧ FrameB Scr d₂ d₃ ∧
        d₃.nreg 150040 = s.edge + 1 ∧ keeps d₃ d₂ [150040] ∧
        d₃.nmem = d₂.nmem := by
    intro d₁ k₁ d₂ w₂ k₂
    have a1 : d₂.nreg 150001 = s.edge := by
      rw [auto k₂, auto k₁, R.h01]
    have a91 : d₂.nreg 150091 = 1 := by
      rw [auto k₂, auto k₁, R.chain.h91]
    exact ⟨_, auto Exec.addN w₂ 150040 150001 150091,
      by grind, by grind, by grind, rfl⟩
  unfold first
  by_cases hsU : s.edge ≤ 5 ∨ s.edge = 2 * C.m + 6
  · have t38 : d.nreg 150090 < d.nreg 150038 := by rw [R.h90, h38, ite_eq_left hsU]; omega
    -- the piece to `6` (with `75 := 6` first)
    have toSix : ¬ Done C.m s.edge e.edge →
        ∃ d' k, Exec P W (.instr (.copyN 150075 150096) ;; pcSV ;; emit ;;
          .instr (.copyN 150040 150096)) d d' k ∧ k ≤ K + 7 ∧ I (ps₀ ++ [pSV s 6]) d' ∧
          d'.nreg 150040 = 6 ∧ (agreesOn r d' d, Keep r → r ≠ 150040) ∧
          (sameBelow A₀ d'.nmem d.nmem) := by
      intro _
      have e₁ := Exec.copyN (P := P) hw 150075 150096
      set d₁ := ({ d with nreg := upd d.nreg 150075 (d.nreg 150096) } : Config) with hd₁
      have k₁ : agreesOn r d₁ d, Keep r := by grind
      obtain ⟨d', k, ex, hk, hI', h40, kp⟩ := leaf_exec hE (pc := pSV s 6) (tgt := 150040)
        d₁ (auto hE.stable) (auto pSV_ok hs hs1 _ (by
          rw [wt_U_to_six C P.sheared hs hsU]; omega))
        (auto pcSV_exec d₁ e₁.wb_right (by rw [auto k₁, R.h01])
          (by rw [auto k₁, R.h02]) (by simp [hd₁, upd, R.chain.h96]))
        ((show ∀ (d₁ : Config), (agreesOn r d₁ d, Keep r) →
      ∀ d₂ : Config, WordsBounded W d₂ → (agreesOn r d₂ d₁, Keep r) →
      ∃ d₃, Exec P W (.instr (.copyN 150040 150096)) d₂ d₃ 1 ∧ FrameB Scr d₂ d₃ ∧
        d₃.nreg 150040 = 6 ∧ keeps d₃ d₂ [150040] ∧
        d₃.nmem = d₂.nmem by
          intro d₁ k₁ d₂ w₂ k₂
          have a96 : d₂.nreg 150096 = 6 := by
            rw [auto k₂, auto k₁, R.chain.h96]
          exact ⟨_, Exec.copyN w₂ 150040 150096, by grind, by grind, by grind, rfl⟩) d₁ k₁)
      exact ⟨d', _, e₁ ;; ex, by omega, hI', h40, by grind⟩
    have notDone : ¬ (e.edge ≤ 5 ∨ e.edge = 2 * C.m + 6) ∨ ¬ uIx s.edge < uIx e.edge →
        ¬ Done C.m s.edge e.edge := by
      grind
    have fin6 : ¬ Done C.m s.edge e.edge → ∀ (d' : Config) (k : ℕ),
        Exec P W (first emit) d d' k → k ≤ K + 20 → I (ps₀ ++ [pSV s 6]) d' →
        d'.nreg 150040 = 6 → (agreesOn r d' d, Keep r → r ≠ 150040) →
        (sameBelow A₀ d'.nmem d.nmem) →
        ∃ d' k p₁, Exec P W (first emit) d d' k ∧ k ≤ K + 20 ∧ I (ps₀ ++ [p₁]) d' ∧
          PcOK P C m₀ h γ p₁ ∧ p₁.s = s ∧
          (Done C.m s.edge e.edge → p₁.e = e ∧ d'.nreg 150043 = 1) ∧
          (¬ Done C.m s.edge e.edge → p₁.e = ⟨c0Of C.m s.edge, 0⟩ ∧
            d'.nreg 150040 = c0Of C.m s.edge ∧ d'.nreg 150043 = d.nreg 150043) ∧
          (agreesOn r d' d, Keep r → r ≠ 150040 → r ≠ 150043) ∧
          (sameBelow A₀ d'.nmem d.nmem) := by
      intro hnd d' k ex hk hI' h40 kp mem
      have hc0 : c0Of C.m s.edge = 6 := by grind
      refine ⟨d', k, pSV s 6, ex, hk, hI', auto pSV_ok hs hs1 _ (by rw [wt_U_to_six C P.sheared hs hsU]; omega), rfl, by grind, by grind [pSV],
        by grind, mem⟩
    by_cases_heU
    · by_cases hlt : uIx s.edge < uIx e.edge
      · -- a single piece through the uncounted block
        have hpv : PcOK P C m₀ h γ (pSE s e) := pSE_ok hs he hs1 he1 (by rw [wt_U_U C P.sheared hs he hsU heU (by grind [uIdx])]; omega)
        obtain ⟨d', k, ex, hk, hI', h43, kp, mem⟩ := leaf_exec hE (pc := pSE s e)
          (tgt := 150043) d hI hpv (auto pcSE_exec d hw R.h01 R.h02 R.h03 R.h04) tc43
        refine ⟨d', _, pSE s e, .ifLtN_true t38 (auto .ifLtN_true _ (auto .ifLtN_true)), by omega, hI', hpv, rfl, fun _ => ⟨rfl, h43⟩,
          by grind, by grind, mem⟩
      · obtain ⟨d', k, ex, hk, hI', h40, kp, mem⟩ := auto toSix
        exact auto fin6 _ d' _ (.ifLtN_true t38 (auto .ifLtN_true _
          (auto .ifLtN_false)))
    · obtain ⟨d', k, ex, hk, hI', h40, kp, mem⟩ := auto toSix
      exact auto fin6 _ d' _ (.ifLtN_true t38 (auto .ifLtN_false))
  · have hc0 : c0Of C.m s.edge = s.edge + 1 := by grind
    -- `75 := e₁ + 1`
    have e₁ := Exec.addN (P := P) hw 150075 150001 150091 (by rw [R.h01, R.chain.h91]; omega)
    set d₁ := ({ d with nreg := upd d.nreg 150075 (d.nreg 150001 + d.nreg 150091) } : Config)
      with hd₁
    have k₁ : agreesOn r d₁ d, Keep r := by grind
    have o75 : d₁.nreg 150075 = s.edge + 1 := by simp [hd₁, upd, R.h01, R.chain.h91]
    have hI₁ := hE.stable _ _ _ hI (auto exec_frameB)
    have a90 : d₁.nreg 150090 = 0 := by rw [auto k₁, R.h90]
    have a32 : d₁.nreg 150032 = 2 * C.m + 6 := by rw [auto k₁, R.h32]
    -- the piece to `e₁ + 1`
    have toNext : ¬ Done C.m s.edge e.edge →
        runs P W (pcSV ;; emit ;; .instr (.addN 150040 150001 150091)) d₁ (K + 6) d',
          I (ps₀ ++ [pSV s (s.edge + 1)]) d' ∧ d'.nreg 150040 = s.edge + 1 ∧
          (agreesOn r d' d₁, Keep r → r ≠ 150040) ∧
          (sameBelow A₀ d'.nmem d₁.nmem) := by
      intro _
      exact leaf_exec hE (pc := pSV s (s.edge + 1)) (tgt := 150040) d₁ hI₁ (auto pSV_ok hs hs1 _
          (auto wt_to_next))
        (auto pcSV_exec d₁ e₁.wb_right (by rw [auto k₁, R.h01])
          (by rw [auto k₁, R.h02]))
        fun d₂ w₂ k₂ => tc40 d₁ k₁ d₂ w₂ k₂
    have finN : ¬ Done C.m s.edge e.edge → ∀ (d' : Config) (k : ℕ),
        Exec P W (first emit) d d' k → k ≤ K + 20 → I (ps₀ ++ [pSV s (s.edge + 1)]) d' →
        d'.nreg 150040 = s.edge + 1 → (agreesOn r d' d₁, Keep r → r ≠ 150040) →
        (sameBelow A₀ d'.nmem d₁.nmem) →
        ∃ d' k p₁, Exec P W (first emit) d d' k ∧ k ≤ K + 20 ∧ I (ps₀ ++ [p₁]) d' ∧
          PcOK P C m₀ h γ p₁ ∧ p₁.s = s ∧
          (Done C.m s.edge e.edge → p₁.e = e ∧ d'.nreg 150043 = 1) ∧
          (¬ Done C.m s.edge e.edge → p₁.e = ⟨c0Of C.m s.edge, 0⟩ ∧
            d'.nreg 150040 = c0Of C.m s.edge ∧ d'.nreg 150043 = d.nreg 150043) ∧
          (agreesOn r d' d, Keep r → r ≠ 150040 → r ≠ 150043) ∧
          (sameBelow A₀ d'.nmem d.nmem) := by
      intro hnd d' k ex hk hI' h40 kp mem
      refine ⟨d', k, pSV s (s.edge + 1), ex, hk, hI', auto pSV_ok hs hs1 _
        (auto wt_to_next), rfl, by grind, by grind [pSV],
        by grind⟩
    by_cases_heU
    · have t39 : d₁.nreg 150090 < d₁.nreg 150039 := by
        grind
      by_cases hnx : s.edge + 1 < 2 * C.m + 6
      · have_hnd
        exact auto finN hnd d' _ (auto .ifLtN_false _ (e₁ ;; .ifLtN_true t39 (auto .ifLtN_true)))
      · -- a single piece from the last edge into the uncounted block
        have hpv : PcOK P C m₀ h γ (pSE s e) := pSE_ok hs he hs1 he1
          (auto wt_last_edge C P.sheared)
        obtain ⟨d', k, ex, hk, hI', h43, kp⟩ := leaf_exec hE (pc := pSE s e)
          (tgt := 150043) (post := fun d₃ => d₃.nreg 150043 = 1) d₁ hI₁ hpv
          (auto pcSE_exec d₁ e₁.wb_right
            (by rw [auto k₁, R.h01])
            (by rw [auto k₁, R.h02])
            (by rw [auto k₁, R.h03])
            (by rw [auto k₁, R.h04]))
          fun d₂ w₂ _ => ⟨_, auto Exec.constN w₂ 150043 1,
            auto exec_frameB (auto Exec.constN (P := P) w₂ 150043 1),
            by config_simp, fun r hr => by simp [hr], rfl⟩
        refine ⟨d', _, pSE s e, auto .ifLtN_false _ (e₁ ;; .ifLtN_true t39 (auto .ifLtN_false)), by omega, hI', hpv, rfl, fun _ => ⟨rfl, h43⟩,
          by grind⟩
    · have_hnd
      exact auto finN hnd d' _ (auto .ifLtN_false _ (e₁ ;; auto .ifLtN_false))

/-- A piece to the end `e` from the walk vertex in `75`, handed to `emit`. -/
theorem leafVE_exec {W A₀ : ℕ} {Pv : Pc → Prop}
    (hE : EmitOK P W emit A₀ Pv I K) (d : Config)
    (hw : WordsBounded W d) (hW : 1 ≤ W) (h75 : d.nreg 150075 = v)
    (h03 : d.nreg 150003 = e.edge) (h04 : d.nreg 150004 = e.hgt) (hI : I ps d)
    (hpv : Pv (pVE v e)) :
    runs P W (pcVE ;; emit) d (K + 5) d', I (ps ++ [pVE v e]) d' ∧
      (agreesOn r d' d, Keep r) ∧ (sameBelow A₀ d'.nmem d.nmem) := by
  obtain ⟨d₁, k₁, e₁, hk₁, hR, fr₁, kp₁⟩ := auto pcVE_exec (P := P) d
  obtain ⟨d₂, k₂, e₂, hk₂, hI₂, kp₂⟩ := hE.run _ _ d₁ e₁.wb_right (auto hE.stable) hR hpv
  exact ⟨d₂, k₁ + k₂, e₁ ;; e₂, by omega, hI₂, by grind⟩

/-- **The last piece**: from the walk vertex `2m + 5` into the uncounted block, or from the start
vertex of the edge of the end when its parameter is positive, or none. -/
theorem final_exec (S : SEnv O P C H Hh h γ m₀ A₀ W)
 (hE : EmitOK P W emit A₀ (PcOK P C m₀ h γ) I K)
    (hD : ChainDescAt m₀ (MD + 1) P.sheared H C) (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh)
    (d : Config) (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀)
    (R : CoreRegs P C H Hh MD h γ mode s e m₀ d)
    (h39 : d.nreg 150039 = if e.edge ≤ 5 ∨ e.edge = 2 * C.m + 6 then 1 else 0) (hI : I ps d)
    (he : C.model.ProperPos P.sheared P.n e) (he1 : e.edge < 2 * C.m + 7) :
    ∃ d' k fin, Exec P W (final emit) d d' k ∧ k ≤ K + 100 * H.length + 2200 ∧
      I (ps ++ fin) d' ∧ (∀ pc ∈ fin, PcOK P C m₀ h γ pc) ∧
      ((InUB C.m e.edge ∨ 0 < C.model.param P.sheared e) →
        fin = [pVE (fOf C.m e.edge) e]) ∧
      (¬ (InUB C.m e.edge ∨ 0 < C.model.param P.sheared e) → fin = []) ∧
      (sameBelow A₀ d'.nmem d.nmem) := by
  have_hWn
  have hm2 := S.hm2'
  have hm1 := C.one_le
  unfold final
  by_cases_heU
  · have hf : fOf C.m e.edge = 2 * C.m + 5 := by grind
    have e₁ := Exec.copyN (P := P) hw 150075 150031
    set d₁ := ({ d with nreg := upd d.nreg 150075 (d.nreg 150031) } : Config) with hd₁
    have k₁ : agreesOn r d₁ d, Keep r := by grind
    have hpv : PcOK P C m₀ h γ (pVE (2 * C.m + 5) e) := auto pVE_ok he he1 _
      (wt_last_to_U C P.sheared he heU)
    obtain ⟨d', k, ex, hk, hI', -, mem⟩ := auto leafVE_exec hE d₁ e₁.wb_right _
      (by simp [hd₁, upd, R.h31]) (by rw [auto k₁, R.h03])
      (by rw [auto k₁, R.h04])
      (auto hE.stable) hpv
    refine ⟨d', _, [pVE (2 * C.m + 5) e], .ifLtN_true (by rw [R.h90, h39, ite_eq_left heU]; omega) (e₁ ;; ex), by omega, hI', ?_,
      by grind⟩
    grind
  · have hf : fOf C.m e.edge = e.edge := by grind
    by_cases h4 : d.nreg 150090 < d.nreg 150004
    · have hh : 1 ≤ e.hgt := by rw [R.h90, R.h04] at h4; omega
      obtain ⟨j, hj⟩ : ∃ j, e.hgt = j + 1 := ⟨e.hgt - 1, by omega⟩
      have hex : e = ⟨e.edge, j + 1⟩ := by rw [← hj]
      obtain ⟨d₁, k₁, e₁, hk₁, o49, o76, r₁, m₁⟩ : runsEq P W (block [.copyN 150049 150003, .subN 150076 150004 150091]) d 2 d₁,
        d₁.nreg 150049 = e.edge ∧ d₁.nreg 150076 = j ∧
          keeps d₁ d [150049, 150076] ∧ d₁.nmem = d.nmem := by
        exec_block
        refine ⟨rfl, by config_simp; exact R.h03, by config_simp; rw [R.h04, R.chain.h91]; omega,
          fun x h1 h2 => ?_, rfl⟩
        simp_upd
      obtain ⟨d₂, k₂, e₂, hk₂, fr₂, i₂, l₂⟩ := auto posP_exec S hD hMD hHh d₁ e₁.wb_right
        _ (R.chain.of_frame fun r hr => r₁ r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega)) (by rw [auto r₁, R.h00])
        (by rw [auto r₁, R.h27]) (by rw [auto r₁, R.h90])
        (by rw [auto r₁, R.h92]) o49 o76 _ _
        (by have := he.2.2; omega)
      have ip : d₂.nreg 150089 = 1 ↔ 0 < C.model.param P.sheared e := by
        rw [hex]; exact i₂.trans (param_pos_iff _ _ (show C.model.ProperPos P.sheared P.n ⟨e.edge, j + 1⟩ by grind)).symm
      have c90 : d₂.nreg 150090 = 0 := by
        rw [(auto exec_frameB e₂ (B := Bd)).1 _ (by decide), auto r₁,
          R.h90]
      have hI₂ := hE.stable _ _ _ hI ((exec_frameB e₁ (by decide)).trans fr₂)
      by_cases hp : d₂.nreg 150090 < d₂.nreg 150089
      · have e₃ := Exec.copyN (P := P) e₂.wb_right 150075 150003
        set d₃ := ({ d₂ with nreg := upd d₂.nreg 150075 (d₂.nreg 150003) } : Config) with hd₃
        have a3 : d₂.nreg 150003 = e.edge := by
          rw [fr₂.1 _ (by decide), auto r₁, R.h03]
        have a4 : d₂.nreg 150004 = e.hgt := by
          rw [fr₂.1 _ (by decide), auto r₁, R.h04]
        have hpv : PcOK P C m₀ h γ (pVE e.edge e) := auto pVE_ok he he1 _
          (auto wt_from_start)
        obtain ⟨d', k, ex, hk, hI', -, mem⟩ := auto leafVE_exec hE d₃ e₃.wb_right _
          _ _ _
          (hE.stable _ _ _ hI₂ ((by grind)))
        refine ⟨d', _, [pVE e.edge e], auto .ifLtN_false _ (.ifLtN_true h4 (e₁ ;; e₂ ;;
          .ifLtN_true hp (e₃ ;; ex))), by omega, hI', ?_, by grind⟩
        all_goals grind
      · have hpos : ¬ 0 < C.model.param P.sheared e := by grind
        refine ⟨d₂, _, [], auto .ifLtN_false _ (.ifLtN_true h4 (e₁ ;; e₂ ;;
          .ifLtN_false hp (.skip e₂.wb_right))), by omega, by grind,
          by simp, by grind,
          fun _ => rfl, by grind⟩
    · have hpos : ¬ 0 < C.model.param P.sheared e := by
        rw [R.h90, R.h04] at h4
        grind [Model.param]
      refine ⟨d, _, [], auto .ifLtN_false _ (.ifLtN_false h4 (.skip hw)), by omega,
        by grind, by simp, by grind, fun _ => rfl,
        by omega⟩
