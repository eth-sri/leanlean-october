module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPassArc

/-!
# WP-C (BuildNF), RAM part 11: the gap test of the main pass

`gapS_exec`: at position `m` of the sorted codes `E` (at `SE`), with the walk position of `E[m]`
in `r42110`, `r42111`: if `m + 1 = 2K` or the key strictly increases from `E[m]` to `E[m + 1]`,
the arc record (region `r43117`, ends `E[m]` and `E[(m + 1) mod 2K]`) and its weight are written
at `AT + 5 A`, `WT + A`, and `A` is incremented; otherwise nothing changes.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs NFLoc
open BuildNF (wposOf)

@[expose] public section

variable {r D H T SE m A AT WT : ℕ}

/-- The registers `gapS` writes. -/
def Bgap (r : ℕ) : Bool :=
  Barc r || BhalfS 42116 42117 r || decide (r = 43106 ∨ r = 43140 ∨ r = 43141 ∨ r = 43142) ||
    decide (42113 ≤ r ∧ r < 42116) || decide (r = 43120)

attribute [grind =] Bgap

theorem wr_gapS : wrM Bgap gapS = true := by
  decide

theorem Bgap_false (h : r < 10000 ∨ (10503 ≤ r ∧ r ≤ 40000) ∨ (40103 ≤ r ∧ r < 41110) ∨
    (41120 ≤ r ∧ r < 42113) ∨ (42117 < r ∧ r < 43102) ∨ (43102 < r ∧ r < 43106) ∨
    (43106 < r ∧ r < 43120) ∨ (43128 ≤ r ∧ r < 43140) ∨ (43142 < r ∧ r < 43150) ∨ 43151 < r) :
    Bgap r = false := by
  simp only [Bgap, Barc_false (r := r) (by omega), BhalfS, Bhalf, Bool.false_or, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  omega

theorem ne_of_bgap (h : Bgap r = false) : r ≠ 43106 ∧ r ≠ 43140 ∧ r ≠ 43141 ∧
    r ≠ 43142 ∧ r ≠ 42113 ∧ r ≠ 42114 ∧ r ≠ 42115 ∧ r ≠ 43120 := by
  grind

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The gap test and the arc.** -/
theorem gapS_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (d : Config)
    (hw : WordsBounded W d) {M : Model} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}
 (hL : M.ChordTriplesOK P.sheared L)
    (hElen : E.length = 2 * L.length) (hEc : ∀ j, j < E.length → E.getD j 0 < 2 * L.length)
    (hm : m < E.length) (h100 : d.nreg 43100 = m) (hN : d.nreg 42001 = E.length)
    (h103 : d.nreg 43103 = SE + m) (h104 : d.nreg 43104 = SE)
    (hSE : ∀ j, j < E.length → d.nmem (SE + j) = E.getD j 0)
    (hT : d.nreg 42000 = T) (hR : RecsAt d.nmem T L) (h102 : d.nreg 42102 = 1)
    (h110 : d.nreg 42110 = (wposOf L (E.getD m 0)).edge)
    (h111 : d.nreg 42111 = (wposOf L (E.getD m 0)).hgt)
    (hD : d.nreg 40000 = D) (hwf : ModelDescWF P H d.nmem D) (hM : ModelDescAt d.nmem D P.sheared M)
    (hHW : H ≤ W) (h23 : d.nreg 41023 = d.nmem D) (h19 : d.nreg 41019 = 1)
    (hA : d.nreg 43102 = A) (hAT : d.nreg 44002 = AT) (hWT : d.nreg 44007 = WT)
    (h1 : d.nreg 43011 = 1) (hATH : H ≤ AT) (hWTH : H ≤ WT)
    (hATW : AT + 5 * A + 4 ≤ W) (hWTW : WT + A + 1 ≤ W) (hTW : T + 8 * L.length ≤ H)
    (hSEW : SE + E.length ≤ W)
    (hcI : ∀ p, p < M.W.n → (M.counted p ↔ d.nreg 44020 ≤ p ∧ p < d.nreg 44020 + d.nreg 44021)) :
    runs P W gapS d 11600 d', FrameM Bgap d d' ∧
      ((m + 1 = E.length ∨ M.key P.sheared (wposOf L (E.getD m 0)) <
          M.key P.sheared (wposOf L (E.getD ((m + 1) % E.length) 0))) →
        d'.nreg 43102 = A + 1 ∧
        ∃ pz, pz ≤ 1 ∧ (pz = 1 ↔ M.counted (wposOf L (E.getD ((m + 1) % E.length) 0)).edge ∧
            M.param P.sheared (wposOf L (E.getD ((m + 1) % E.length) 0)) ≠ 0) ∧
          d'.nmem = upd (wr5 d.nmem (AT + 5 * A) (d.nreg 43117)
              (wposOf L (E.getD m 0)).edge (wposOf L (E.getD m 0)).hgt
              (wposOf L (E.getD ((m + 1) % E.length) 0)).edge
              (wposOf L (E.getD ((m + 1) % E.length) 0)).hgt) (WT + A)
            (wtG (d.nreg 44020) (d.nreg 44021) (wposOf L (E.getD m 0)).edge
              (wposOf L (E.getD ((m + 1) % E.length) 0)).edge pz
              (if m + 1 < E.length then 1 else 0))) ∧
      (¬ (m + 1 = E.length ∨ M.key P.sheared (wposOf L (E.getD m 0)) <
          M.key P.sheared (wposOf L (E.getD ((m + 1) % E.length) 0))) →
        d'.nreg 43102 = A ∧ d'.nmem = d.nmem) := by
  have_hn
  obtain ⟨hDW, hCW⟩ := locChainWF_of hwf hHW hWn
  set N := E.length with hNdef
  set m' := (m + 1) % N with hm'
  set c := E.getD m 0 with hc
  set c' := E.getD m' 0 with hc'
  have hcK := hEc m hm
  have hc'K := hEc m' (auto Nat.mod_lt)
  have ee := edge_lt hL hc'K
  obtain ⟨r0, r1, -⟩ := hR c' hc'K
  -- the step `m + 1`
  have x₀ := auto Exec.addN (P := P) hw 43106 43100 43011
  set d₀ := { d with nreg := upd d.nreg 43106 (d.nreg 43100 + d.nreg 43011) } with hd₀
  have g₀ : keeps d₀ d [43106] := by grind
  have v₀ : d₀.nreg 43106 = m + 1 := by grind
  -- loading the end code and its record, common to both branches
  have load : ∀ {e : Config}, WordsBounded W e → e.nmem = d.nmem → e.nreg 43141 = c' →
      e.nreg 42000 = T → e.nreg 42102 = 1 →
      runsEq P W (loadRec 43141 43142 42113) e 8 e',
        e'.nreg 42113 = (wposOf L c').edge ∧ e'.nreg 42114 = (wposOf L c').hgt ∧
        keeps e' e [43142, 42113, 42114, 42115] ∧
        e'.nmem = e.nmem := fun {e} we me e141 e42 e102 => by
    obtain ⟨e', k, x, hk, v1, v2, -, fr, mm, -⟩ := loadRec_exec e we (ad := 43142) (o := 42113) e141 e42 e102
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    exact ⟨e', k, x, hk, by grind, by grind, fr, mm⟩
  -- the arc, common to both branches
  have arc : ∀ {e : Config}, WordsBounded W e → e.nmem = d.nmem →
      (agreesOn r e d, Bgap r = false) → e.nreg 43102 = A →
      e.nreg 42110 = d.nreg 42110 →
      e.nreg 42113 = (wposOf L c').edge → e.nreg 42114 = (wposOf L c').hgt →
      e.nreg 43120 = (if m + 1 < N then 1 else 0) → e.nreg 43117 = d.nreg 43117 →
      e.nreg 44020 = d.nreg 44020 → e.nreg 44021 = d.nreg 44021 →
      runs P W arcS e 6040 e', FrameM Barc e e' ∧ e'.nreg 43102 = A + 1 ∧
        ∃ pz, pz ≤ 1 ∧ (pz = 1 ↔ M.counted (wposOf L c').edge ∧
            M.param P.sheared (wposOf L c') ≠ 0) ∧
          e'.nmem = upd (wr5 d.nmem (AT + 5 * A) (d.nreg 43117)
              (wposOf L c).edge (wposOf L c).hgt (wposOf L c').edge (wposOf L c').hgt) (WT + A)
            (wtG (d.nreg 44020) (d.nreg 44021) (wposOf L c).edge (wposOf L c').edge pz
              (if m + 1 < N then 1 else 0)) :=
      fun {e} we me fe e102 e110 e113 e114 e120 e117 e20 e21 => by
    obtain ⟨e', k, x, hk, fr, v, pz, pz1, pziff, mm⟩ := auto arcS_exec hG hWn e we (M := M)
      (by rw [fe _ (auto Bgap_false), hD]) _ _ hHW
      (by rw [fe _ (auto Bgap_false), h23, me]) (by rw [fe _ (auto Bgap_false), h19])
      e102 (by rw [fe _ (auto Bgap_false), hAT])
      (by rw [fe _ (auto Bgap_false), hWT]) (by rw [fe _ (auto Bgap_false), h1])
      (by rw [e120]; split_ifs <;> omega) _ (by rw [e114]; exact (properPos_ev hL hc'K).2.2)
      hATH hATW hWTW (by rw [e20, e21]; omega)
    refine ⟨e', k, x, hk, fr, v, pz, pz1, by rw [e113, e114] at pziff; omega, ?_⟩
    rw [mm, me, e117, e110, h110, fe 42111 (auto Bgap_false), h111, e113, e114, e20, e21,
      e120]
  refine spec_seq ⟨d₀, 1, x₀, ?_⟩
  have hsame : d₀.nmem = d.nmem := rfl
  by_cases hlt : m + 1 < N
  · -- no wrap: compare with `E[m + 1]`
    refine spec_ifLtN_true (by grind) ?_
    obtain ⟨d₁, X1, g₁, v₁, mm₁⟩ : ∃ d₁, Exec P W (block [.addN 43140 43103 43011,
        .loadN 43141 43140]) d₀ d₁ 2 ∧ keeps d₁ d₀ [43140, 43141] ∧
        d₁.nreg 43141 = c' ∧ d₁.nmem = d.nmem := by
      have y1 := auto Exec.addN (P := P) x₀.wb_right 43140 43103 43011
      have y2 := Exec.loadN (P := P) y1.wb_right 43141 43140
      refine ⟨_, y1 ;; y2 ;; .skip y2.wb_right, fun r a1 a2 => by grind, ?_, rfl⟩
      simp only [upd_same]
      rwd [g₀, g₀, h103, h1, hsame, show SE + m + 1 = SE + (m + 1)
        by omega, hSE _ hlt, hc', show m' = m + 1 from Nat.mod_eq_of_lt hlt]
    obtain ⟨d₂, k₂, x₂, hk₂, e₂, h₂, g₂, mm₂⟩ := load X1.wb_right mm₁ v₁
      (by grind)
      (by grind)
    have G₂ : keeps d₂ d [43106, 43140, 43141, 43142, 42113, 42114, 42115] := fun r a1 a2 a3 a4 a5 a6 a7 => by
      rw [g₂ r a4 a5 a6 a7, g₁ r a2 a3, g₀ r a1]
    have ec := edge_lt hL hcK
    obtain ⟨d₃, k₃, x₃, hk₃, -, dst₃, f₃⟩ := halfS_exec hG (by grind) d₂ x₂.wb_right
      (qe := 42110) (qh := 42111) (se := 42113) (sh := 42114) (dd := 42116) (dst := 42117)
      (by decide) (by decide) (by decide) (by grind) (by grind)
      (M := M) (by grind)
      (by rw [G₂ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), h110]; omega)
      (by rwd [G₂, h111]; exact (properPos_ev hL hcK).2.2)
    have hbit : d₃.nreg 42117 = if M.key P.sheared (wposOf L c') ≤ M.key P.sheared (wposOf L c)
        then 1 else 0 := by
      rwd [dst₃, G₂, G₂, h110, h111, e₂, h₂]
      have := keyDec_ev hL hc'K hcK
      by_cases hk : M.key P.sheared (wposOf L c') ≤ M.key P.sheared (wposOf L c)
      · rw [ite_eq_left (this.2 hk), ite_eq_left hk]
      · rw [ite_eq_right (by grind), ite_eq_right hk]
    have G₃ : agreesOn r d₃ d, Bgap r = false := fun r hr => by
      grind [ne_of_bgap]
    have o₃ : d₃.nreg 43011 = 1 := by rw [G₃ _ (auto Bgap_false), h1]
    have mm₃ : d₃.nmem = d.nmem := by rw [f₃.2.2.1, show d₂.nmem = d.nmem by grind]
    have e113₃ : d₃.nreg 42113 = (wposOf L c').edge := by rwd [f₃.1, e₂]
    have e114₃ : d₃.nreg 42114 = (wposOf L c').hgt := by rwd [f₃.1, h₂]
    have e102₃ : d₃.nreg 43102 = A := by
      rwd [f₃.1, G₂, hA]
    have X0 : ∀ {s : Stmt} {d' : Config} {k : ℕ}, Exec P W s d₃ d' k →
        Exec P W (block [.addN 43140 43103 43011, .loadN 43141 43140] ;;
          loadRec 43141 43142 42113 ;; halfS 42110 42111 42113 42114 42116 42117 ;; s)
          d₀ d' (2 + (k₂ + (k₃ + k))) := fun x => X1 ;; x₂ ;; x₃ ;; x
    by_cases hg : M.key P.sheared (wposOf L c) < M.key P.sheared (wposOf L c')
    · -- a gap: the arc
      have b0 : d₃.nreg 42117 = 0 := by grind
      have z1 := auto Exec.constN (P := P) x₃.wb_right 43120 1
      set d₄ := { d₃ with nreg := upd d₃.nreg 43120 1 } with hd₄
      have g₄ : keeps d₄ d₃ [43120] := fun r hr => by grind
      obtain ⟨d₅, k₅, x₅, hk₅, fr₅, v₅, pz, pz1, pziff, mm₅⟩ := auto arc z1.wb_right
        _
        (fun r hr => by rw [g₄ r (ne_of_bgap hr).2.2.2.2.2.2.2, G₃ r hr])
        _
        (by rwd [g₄, G₃ _ (auto Bgap_false)])
        _ _
        _
        (by rwd [g₄, G₃ _ (auto Bgap_false)])
        (by rwd [g₄, G₃ _ (auto Bgap_false)])
        (by rwd [g₄, G₃ _ (auto Bgap_false)])
      have X := X0 (auto .ifLtN_true (a := 42117) (b := 43011) (e := .skip)
        _ (z1 ;; x₅))
      refine ⟨d₅, _, X, by omega, exec_frameM (Exec.seq x₀ (auto Exec.ifLtN_true)) wr_gapS,
        fun _ => ⟨v₅, pz, pz1, pziff, mm₅⟩, by grind⟩
    · -- no gap
      have b1 : d₃.nreg 42117 = 1 := by grind
      have X := X0 (auto .ifLtN_false (a := 42117) (b := 43011) (t := .instr (.constN 43120 1) ;; arcS)
        _ (.skip x₃.wb_right))
      refine ⟨d₃, _, X, by omega, exec_frameM (Exec.seq x₀ (auto Exec.ifLtN_true)) wr_gapS,
        by grind, by grind⟩
  · -- the wrap: the end is `E[0]`
    refine spec_ifLtN_false (by grind) ?_
    obtain ⟨d₁, X1, g₁, v₁, mm₁⟩ : ∃ d₁, Exec P W (.instr (.loadN 43141 43104)) d₀ d₁ 1 ∧
        keeps d₁ d₀ [43141] ∧ d₁.nreg 43141 = c' ∧ d₁.nmem = d.nmem := by
      refine ⟨_, Exec.loadN x₀.wb_right 43141 43104, fun r a1 => by grind, ?_, rfl⟩
      simp only [upd_same]
      rwd [g₀, h104, hsame, ← Nat.add_zero SE, hSE, hc', show m' = 0 by rw [hm', show m + 1 = N by omega, Nat.mod_self]]
    obtain ⟨d₂, k₂, x₂, hk₂, e₂, h₂, g₂, mm₂⟩ := auto load X1.wb_right
    have G₂ : agreesOn r d₂ d, Bgap r = false := fun r hr => by
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := ne_of_bgap hr
      rw [auto g₂ r, g₁ r n3, g₀ r n1]
    have e102₂ : d₂.nreg 43102 = A := by
      rwd [g₂, g₁,
        g₀, hA]
    have z1 := Exec.constN (P := P) x₂.wb_right 43120 0 (Nat.zero_le _)
    set d₄ := { d₂ with nreg := upd d₂.nreg 43120 0 } with hd₄
    have g₄ : keeps d₄ d₂ [43120] := fun r hr => by grind
    obtain ⟨d₅, k₅, x₅, hk₅, fr₅, v₅, pz, pz1, pziff, mm₅⟩ := auto arc z1.wb_right
      _
      (fun r hr => by rw [g₄ r (ne_of_bgap hr).2.2.2.2.2.2.2, G₂ r hr])
      _
      (by rwd [g₄, G₂ _ (auto Bgap_false)])
      _ _
      _
      (by rwd [g₄, G₂ _ (auto Bgap_false)])
      (by rwd [g₄, G₂ _ (auto Bgap_false)])
      (by rwd [g₄, G₂ _ (auto Bgap_false)])
    refine ⟨d₅, _, X1 ;; x₂ ;; z1 ;; x₅, by omega, exec_frameM (Exec.seq x₀ (auto Exec.ifLtN_false _ (X1 ;; x₂ ;; z1 ;; x₅))) wr_gapS,
      fun _ => ⟨v₅, pz, pz1, pziff, mm₅⟩, by omega⟩
