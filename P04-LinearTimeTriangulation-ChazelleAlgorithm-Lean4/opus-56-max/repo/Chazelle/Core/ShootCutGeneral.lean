module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutArc

/-!
# WP-G, part 32: the general case on the RAM

`general_exec`: the flags of the uncounted block, the final vertex `f` (`41`), the first piece,
then (unless the first piece is the whole subarc) the main loop and the last piece.  The pieces
tile the subarc (`ArcOK`), are valid, and there are `O(log γ)` of them.
-/

namespace Chazelle.Core.ShootCut

open Machine Programs SignK
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {MD mode K : ℕ} {s e : WPos}

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

theorem CoreRegs.of_low {c c' : Config}
    (R : CoreRegs P C H Hh MD h γ mode s e m₀ c)
    (hk : agreesOn r c' c, 150000 ≤ r → r < 150037 → r ≠ 150030)
    (h90 : c'.nreg 150090 = 0) (h91 : c'.nreg 150091 = 1) (h92 : c'.nreg 150092 = 2)
    (h93 : c'.nreg 150093 = 3) (h96 : c'.nreg 150096 = 6) :
    CoreRegs P C H Hh MD h γ mode s e m₀ c' := by
  have k : agreesOn r c' c, 150000 ≤ r → r < 150030 ∨ (150030 < r ∧ r < 150037) := by grind
  exact_k

/-- The cost bound of the general case. -/
def genCost (K γ : ℕ) : ℕ := 1100 * ((2 * K + 90) * (Nat.log 2 γ + 1) + 1702) + 2 * K + 20000

attribute [grind =] genCost

/-- **The general case.** -/
theorem general_exec (S : SEnv O P C H Hh h γ m₀ A₀ W) {emit : Stmt}
    {I : List Pc → Config → Prop} (hE : EmitOK P W emit A₀ (PcOK P C m₀ h γ) I K)
    {ps₀ : List Pc}
    (hD : ChainDescAt m₀ (MD + 1) P.sheared H C) (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh)
    (d : Config) (hw : WordsBounded W d) (R : CoreRegs P C H Hh MD h γ mode s e m₀ d)
    (hm : sameBelow A₀ d.nmem m₀) (hI : I ps₀ d)
    (hs : C.model.ProperPos P.sheared P.n s) (he : C.model.ProperPos P.sheared P.n e)
    (hs1 : s.edge < 2 * C.m + 7) (he1 : e.edge < 2 * C.m + 7)
    (hsame : ¬ (s.edge = e.edge ∧ C.model.key P.sheared s < C.model.key P.sheared e))
    (hwt : C.model.arcWt (C.model.key P.sheared s) (C.model.key P.sheared e) ≤ γ) :
    ∃ d' k ps, Exec P W (general emit) d d' k ∧ k ≤ genCost K γ ∧ I (ps₀ ++ ps) d' ∧
      ArcOK C P.sheared s e ps ∧ (∀ pc ∈ ps, PcOK P C m₀ h γ pc) ∧
      ps.length ≤ 2100 * (Nat.log 2 γ + 1) ∧ (sameBelow A₀ d'.nmem m₀) := by
  have_hWn
  have hm2 := S.hm2'
  have hm1 := C.one_le
  set_n
  -- the flags of the uncounted block
  obtain ⟨d₁, k₁, e₁, hk₁, o38, o37, r₁, m₁⟩ := auto uFlag_exec (P := P) d hw 150001 150038 150037
    _ _ _ R.h01 hs1 R.chain.h96 R.chain.h91 R.h32
  obtain ⟨d₂, k₂, e₂, hk₂, o39, o30, r₂, m₂⟩ := auto uFlag_exec (P := P) d₁ e₁.wb_right 150003 150039
    150030 _ _ _ (by rw [auto r₁, R.h03]) he1
    (by rw [auto r₁, R.chain.h96])
    (by rw [auto r₁, R.chain.h91])
    (by rw [auto r₁, R.h32])
  have g₂ : keeps d₂ d [150037, 150038, 150039, 150030] :=
    by grind
  obtain ⟨d₃, k₃, e₃, hk₃, o41, r₃, m₃⟩ : runs P W (.ifLtN 150090 150039
      (.instr (.copyN 150041 150031)) (.instr (.copyN 150041 150003))) d₂ 3 d₃,
    d₃.nreg 150041 = fOf C.m e.edge ∧ keeps d₃ d₂ [150041] ∧
      d₃.nmem = d₂.nmem := by
    unfold fOf
    have a90 : d₂.nreg 150090 = 0 := by
      rw [auto g₂ 150090, R.h90]
    by_cases_heU
    · refine spec_ifLtN_true (by grind) (spec_instr (Exec.copyN e₂.wb_right _ _) fun _ => ⟨by omega, ?_,
          fun x hx => by simp [hx], rfl⟩)
      config_simp; rw [show d₂.nreg 150031 = 2 * C.m + 5 by
                       rw [auto g₂ 150031, R.h31], ite_eq_left heU]
    · refine spec_ifLtN_false (by grind) (spec_instr (Exec.copyN e₂.wb_right _ _) fun _ => ⟨by omega, ?_,
          fun x hx => by simp [hx], rfl⟩)
      config_simp; rw [show d₂.nreg 150003 = e.edge by
                       rw [auto g₂ 150003, R.h03], ite_eq_right heU]
  -- `43 := 0`
  have e₄ := auto Exec.constN (P := P) e₃.wb_right 150043 0
  set d₄ := ({ d₃ with nreg := upd d₃.nreg 150043 0 } : Config) with hd₄
  have g₄ : keeps d₄ d [150037, 150038, 150039, 150030, 150041, 150043] := fun x h1 h2 h3 h4 h5 h6 => by
    simp only [hd₄, upd]; rw [ite_eq_right h6, r₃ x h5, auto g₂ x]
  have R₄ : CoreRegs P C H Hh MD h γ mode s e m₀ d₄ := R.of_low
    (fun r h1 h2 h3 => auto g₄ r)
    (by rw [auto g₄, R.h90])
    (by rw [auto g₄, R.chain.h91])
    (by rw [auto g₄, R.h92])
    (by rw [auto g₄, R.chain.h93])
    (by rw [auto g₄, R.chain.h96])
  have hm₄ : sameBelow A₀ d₄.nmem m₀ := fun a ha => by
    show d₃.nmem a = m₀ a; rw [m₃, m₂, m₁]; exact hm a ha
  have b39 : d₄.nreg 150039 = if e.edge ≤ 5 ∨ e.edge = 2 * C.m + 6 then 1 else 0 := by
    simp only [hd₄, upd]; rw [auto ite_eq_right, auto r₃]; exact o39
  obtain ⟨d₅, k₅, p₁, ex₅, hk₅, hI₅, hp₁, hp₁s, hdone, hndone, kp₅, mem₅⟩ :=
    auto first_exec S hE (ps₀ := ps₀) d₄ e₄.wb_right R₄ (by
      simp only [hd₄, upd]; rw [auto ite_eq_right, auto r₃, auto r₂]
      exact o38) (by
      simp only [hd₄, upd]; rw [auto ite_eq_right, auto r₃, auto r₂]
      exact o37) b39 (by simp only [hd₄, upd]; rw [auto ite_eq_right, auto r₃]; exact o30) (hE.stable _ _ _ hI (((exec_frameB e₁ (by decide)).trans
        (auto exec_frameB)).trans ((exec_frameB e₃ (by decide)).trans
          (auto exec_frameB))))
  have R₅ : CoreRegs P C H Hh MD h γ mode s e m₀ d₅ := R₄.of_low
    (fun r h1 h2 h3 => auto kp₅ r (Or.inl ⟨h1, by omega⟩))
    (by rw [auto kp₅ _ (by unfold Keep; omega), R₄.h90])
    (by rw [auto kp₅ _ (by unfold Keep; omega), R₄.chain.h91])
    (by rw [auto kp₅ _ (by unfold Keep; omega), R₄.h92])
    (by rw [auto kp₅ _ (by unfold Keep; omega), R₄.chain.h93])
    (by rw [auto kp₅ _ (by unfold Keep; omega), R₄.chain.h96])
  have hm₅ : sameBelow A₀ d₅.nmem m₀ := fun a ha => by rw [mem₅ a ha]; exact hm₄ a ha
  have hpre : ∀ {d' : Config} {k : ℕ}, Exec P W (.ifLtN 150043 150091
      (setFlag ;; mainLoop emit ;; final emit) .skip) d₅ d' k →
      Exec P W (general emit) d d' ((k₁ + k₂) + (k₃ + (1 + (k₅ + k)))) := fun ex => by
    unfold general; exact (e₁ ;; e₂) ;; e₃ ;; e₄ ;; ex₅ ;; ex
  by_cases hd43 : d₅.nreg 150043 < d₅.nreg 150091
  · -- the main loop and the last piece
    have hnd : ¬ Done C.m s.edge e.edge := fun hd => by rw [(hdone hd).2, R₅.chain.h91] at hd43; omega
    obtain ⟨hp₁e, h40, h43⟩ := hndone hnd
    obtain ⟨U₀, F, hU₀, hksU, hF, hUF, hFU, hFT, hfin1, hfin2⟩ :=
      plan C P.sheared hs he hs1 he1 hsame hnd
    set ks := C.model.key P.sheared s
    set ke := C.model.key P.sheared e
    have kS := key_range hs hs1
    have kE := key_range he he1
    obtain ⟨d₆, k₆, e₆, hk₆, o42, r₆, m₆⟩ := auto setFlag_exec (P := P) d₅ ex₅.wb_right
    have a40 : d₆.nreg 150040 = U₀ % n := by rw [auto r₆, h40, hU₀]
    have a41 : d₆.nreg 150041 = F % n := by
      rw [auto r₆, auto kp₅ _ (by unfold Keep; omega), show d₄.nreg 150041 = fOf C.m e.edge by
          simp only [hd₄, upd]; rw [auto ite_eq_right]; exact o41, hF]
    have hc0 : 6 ≤ U₀ % n ∧ U₀ % n ≤ 2 * C.m + 6 := by
      rw [hU₀]; unfold c0Of; split_ifs <;> omega
    have hf : 6 ≤ F % n ∧ F % n ≤ 2 * C.m + 5 := by
      rw [hF]; unfold fOf; split_ifs <;> omega
    have hUof : Uof U₀ n (U₀ % n) = U₀ := auto Uof_eq
    obtain ⟨d₇, k₇, e₇, hL₇, hU₇, hk₇⟩ := mainLoop_exec S hE ⟨hUF, hFU, hf.1, hf.2, fun v L hv hvF h6 hL => le_trans
        (arcWt_ge C kS kE ⟨0, by ring⟩ (T_unw ks ke _) (by
          have := len_le ((2 * C.m + 7 : ℕ) : ℝ) ks ke kS.1 kE.2; linarith) h6 hL
          (by have : (U₀ : ℝ) ≤ v := by exact_mod_cast hv
              linarith)
          (by have : ((v + L : ℕ) : ℝ) ≤ F := by exact_mod_cast hvF
              push_cast at this; linarith)) hwt⟩ d₆ a41 d₆ (show LoopI P C H Hh MD h γ mode s e m₀ A₀ W I (ps₀ ++ [p₁]) U₀ F
        (mu C P.sheared.n H F U₀) d₆ d₆ by
        refine ⟨e₆.wb_right, R₅.of_frame' (fun r h1 h2 h3 h4 => r₆ r h4) (by rw [auto r₆]; exact R₅.h90)
          (by rw [auto r₆]; exact R₅.chain.h91) (by rw [auto r₆]; exact R₅.h92)
          (by rw [auto r₆]; exact R₅.chain.h93) (by rw [auto r₆]; exact R₅.chain.h96),
          fun a ha => by rw [m₆]; exact hm₅ a ha, fun _ _ _ _ _ => rfl, by rw [a40]; omega,
          by rw [a40]; omega, by rw [a40, hUof]; exact hUF, ?_, [], ?_, by simpa using hE.stable _ _ _ hI₅ (auto exec_frameB),
          by simp, by rw [a40, hUof]; simp⟩
        · rw [o42, a40, hUof, show d₅.nreg 150040 = U₀ % n by rw [h40, hU₀],
            show d₅.nreg 150041 = F % n by rw [← a41, auto r₆]]
          exact auto flag_of
        · rw [a40, hUof]; rfl)
    obtain ⟨w₇, R₇, hm₇, hk₇', -, -, -, -, loop, hpath, hI₇, hok₇, hcnt⟩ := hL₇
    rw [hU₇] at hpath hcnt
    -- the last piece
    obtain ⟨d₈, k₈, fin, e₈, hk₈, hI₈, hok₈, hfinY, hfinN, mem₈⟩ := auto final_exec S hE
      (ps := ps₀ ++ [p₁] ++ loop) hD hMD hHh d₇ w₇ hm₇ R₇
      (by rw [auto hk₇', auto r₆,
        auto kp₅ _ (by unfold Keep; omega), b39])
    -- the pieces
    have hfin : (fin = [pVE (F % n) e] ∧ (F : ℝ) < ks + len ((2 * C.m + 7 : ℕ) : ℝ) ks ke) ∨
        (fin = [] ∧ (F : ℝ) = ks + len ((2 * C.m + 7 : ℕ) : ℝ) ks ke) := by
      by_cases hc : InUB C.m e.edge ∨ 0 < C.model.param P.sheared e
      · left; rw [hfinY hc, hF]; exact ⟨rfl, hfin1 hc⟩
      · right; exact ⟨hfinN hc, hfin2 hc⟩
    have hok : ∀ pc ∈ p₁ :: (loop ++ fin), PcOK P C m₀ h γ pc := by
      intro pc hpc
      rcases List.mem_cons.1 hpc with rfl | hpc
      · exact hp₁
      · rcases List.mem_append.1 hpc with hpc | hpc
        · exact hok₇ pc hpc
        · exact hok₈ pc hpc
    have hμ : mu C P.sheared.n H F U₀ ≤ 1031 := by
      have h1 := mu_le (C := C) (nQ := P.sheared.n) (H := H) F U₀
      have h2 := auto card_brkU_le (C := C) (nQ := P.sheared.n) (H := H)
        (by rw [S.hQn]; omega) (by rw [S.hQn]; exact S.hwf) (U := U₀) (F := F)
      have := S.hlen
      omega
    have hfinL : fin.length ≤ 1 := by rcases hfin with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    refine ⟨d₈, _, p₁ :: (loop ++ fin), hpre (.ifLtN_true hd43 (e₆ ;; e₇ ;; e₈)), ?_,
      by simpa using hI₈, auto arcOK_general hs he hs1 he1 hp₁s (by rw [hp₁e, hU₀]) (by exact_mod_cast hksU), hok, ?_, fun a ha => by rw [mem₈ a ha]; exact hm₇ a ha⟩
    · have hcl : ((2 * K + 90) * (Nat.log 2 γ + 1) + 1702) * mu C P.sheared.n H F U₀ ≤
          ((2 * K + 90) * (Nat.log 2 γ + 1) + 1702) * 1031 := Nat.mul_le_mul_left _ hμ
      rw [a40, hUof] at hk₇
      unfold genCost
      have := S.hlen
      omega
    · simp only [List.length_cons, List.length_append]
      have e1 : 2 * (Nat.log 2 γ + 1) * mu C P.sheared.n H F U₀ ≤ 2 * (Nat.log 2 γ + 1) * 1031 :=
        Nat.mul_le_mul_left _ hμ
      have e2 : 2 * (Nat.log 2 γ + 1) * 1031 + 3 ≤ 2100 * (Nat.log 2 γ + 1) := by omega
      omega
  · -- a single piece
    obtain ⟨hp₁e, -⟩ := hdone (by
        by_contra hnd
        rw [(hndone hnd).2.2, show d₄.nreg 150043 = 0 by simp [hd₄], R₅.chain.h91] at hd43; omega)
    refine ⟨d₅, _, [p₁], hpre (.ifLtN_false hd43 (.skip ex₅.wb_right)), ?_, hI₅,
      auto arcOK_single, by simpa using hp₁, ?_, hm₅⟩
    · unfold genCost; omega
    · simp; omega
