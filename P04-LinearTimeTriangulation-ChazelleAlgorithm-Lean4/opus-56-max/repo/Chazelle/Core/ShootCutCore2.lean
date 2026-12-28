module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutGeneral

/-!
# WP-G, part 33: the set-up and the whole core

* `cPre_exec`: the constants, the chain descriptor, the grade-table handles, the tour start and
  the number of host points (`CoreRegs`);
* `core_exec`: **the core** hands pieces that tile the subarc (`ArcOK`), are valid (`PcOK`), and
  number `O(log γ)`, in `O((K + 1) log γ)` steps (`K` the cost of `emit`).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK NFLoc

@[expose] public section

variable {MD Hh' cs cm a T bit mode K : ℕ} {s e : WPos}

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

section
variable (d : Config) (hw : WordsBounded W d)
include hw

theorem cHead1_exec
    (h00 : d.nreg 150000 = MD) (h91 : d.nreg 150091 = 1) (mA : d.nmem (MD + 1) = Hh')
    (mB : d.nmem (MD + 1 + 1) = cs) (mC : d.nmem (MD + 1 + 1 + 1) = cm) (hMW : MD + 3 ≤ W) :
    runsEq P W cHead1 d 6 d', d'.nreg 150021 = Hh' ∧ d'.nreg 150022 = cs ∧
      d'.nreg 150023 = cm ∧ d'.nreg 150075 = MD + 1 + 1 + 1 ∧
      keeps d' d [150021, 150022, 150023, 150075] ∧
      d'.nmem = d.nmem := by
  exec_block
  all_goals grind

theorem cHead2_exec
    (h75 : d.nreg 150075 = a) (h91 : d.nreg 150091 = 1) (h96 : d.nreg 150096 = 6)
    (h23 : d.nreg 150023 = cm) (mD : d.nmem (a + 1) = T) (mE : d.nmem (a + 1 + 1) = bit)
    (hMW : a + 2 ≤ W) (hcW : 2 * cm + 6 ≤ W) :
    runsEq P W cHead2 d 7 d', d'.nreg 150024 = T ∧ d'.nreg 150025 = bit ∧
      d'.nreg 150029 = 2 * cm ∧ d'.nreg 150032 = 2 * cm + 6 ∧ d'.nreg 150031 = 2 * cm + 5 ∧
      keeps d' d [150024, 150025, 150029, 150031, 150032, 150075] ∧ d'.nmem = d.nmem := by
  exec_block
  all_goals grind

theorem cHead3_exec {h : ℕ} {m₀ : ℕ → ℕ}
    (h13 : d.nreg 150013 = h) (h91 : d.nreg 150091 = 1) (h92 : d.nreg 150092 = 2)
    (h93 : d.nreg 150093 = 3) (mh : d.nmem h = m₀ h) (mh1 : d.nmem (h + 1) = m₀ (h + 1))
    (mh2 : d.nmem (h + 2) = m₀ (h + 2)) (mh3 : d.nmem (h + 3) = m₀ (h + 3))
    (hnW : P.n ≤ W) (hhW : h + 3 ≤ W) (hsW : m₀ (h + 1) + 2 ≤ W) :
    runsEq P W cHead3 d 9 d', d'.nreg 150027 = P.n ∧ d'.nreg 150033 = m₀ h ∧
      d'.nreg 150036 = m₀ (h + 1) + 2 ∧ d'.nreg 150034 = m₀ (h + 2) ∧
      d'.nreg 150035 = m₀ (h + 3) ∧
      keeps d' d [150027, 150033, 150034, 150035, 150036, 150075, 150076] ∧ d'.nmem = d.nmem := by
  exec_block
  all_goals first | exact hnW | (config_simp; rw [h13, h91]; omega) |
    (grind; omega) | (config_simp; rw [h13, h92]; omega) |
    (config_simp; rw [h13, h93]; omega) | skip
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun x h1 h2 h3 h4 h5 h6 h7 => ?_, rfl⟩
  · config_simp
  · grind
  · config_simp; rw [h13, h91, mh1, h92]
  · grind
  · grind
  · simp only [upd]; grind

end

section
variable (S : SEnv O P C H Hh h γ m₀ A₀ W)
include S

/-- **The set-up of the core.** -/
theorem cPre_exec
    (hD : ChainDescAt m₀ (MD + 1) P.sheared H C) (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh)
    (d : Config) (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀)
    (h00 : d.nreg 150000 = MD) (h01 : d.nreg 150001 = s.edge) (h02 : d.nreg 150002 = s.hgt)
    (h03 : d.nreg 150003 = e.edge) (h04 : d.nreg 150004 = e.hgt) (h09 : d.nreg 150009 = γ)
    (h13 : d.nreg 150013 = h) (h20 : d.nreg 150020 = mode) :
    runs P W cPre d (12 * H.length + 60) d',
      CoreRegs P C H Hh MD h γ mode s e m₀ d' ∧ FrameB Scr d d' := by
  have_hWn
  have hm2 := S.hm2'
  have hAW := S.hAW
  have hN := S.hN
  have hNn := S.hNn
  obtain ⟨hh3, -, -⟩ := grade_low S.hR
  obtain ⟨-, hpow, -⟩ := grade_low S.hR
  have hp0 := auto hpow 0
  obtain ⟨hHost, hP, hs', hm', hT', hb'⟩ := hD
  have hT := C.topIdx_le
  -- the constants
  obtain ⟨d₁, k₁, e₁, hk₁, c90, c91, c92, c93, c96, r₁, m₁⟩ := auto cInit_exec (P := P) d
  have g₁ : agreesOn x d₁ d, x < 150090 := by grind
  have mm : sameBelow A₀ d₁.nmem m₀ := by grind
  have mD : d₁.nmem (MD + 1 + 1 + 1 + 1) = C.topIdx := by grind
  have mh : d₁.nmem h = m₀ h := by grind
  have mh1 : d₁.nmem (h + 1) = m₀ (h + 1) := by grind
  have mh2 : d₁.nmem (h + 2) = m₀ (h + 2) := by grind
  have mh3 : d₁.nmem (h + 3) = m₀ (h + 3) := by grind
  obtain ⟨d₂, k₂, e₂, hk₂, o21, o22, o23, o75, r₂, m₂⟩ := auto cHead1_exec (P := P) d₁ e₁.wb_right _ c91 (show d₁.nmem (MD + 1) = Hh by grind) (show d₁.nmem (MD + 1 + 1) = C.s by grind) (show d₁.nmem (MD + 1 + 1 + 1) = C.m by grind)
  obtain ⟨d₃, k₃, e₃, hk₃, o24, o25, o29, o32, o31, r₃, m₃⟩ := auto cHead2_exec (P := P) d₂ e₂.wb_right
    o75 _
    _ o23 (show d₂.nmem (MD + 1 + 1 + 1 + 1) = C.topIdx by grind) (show d₂.nmem (MD + 1 + 1 + 1 + 1 + 1) = m₀ (MD + 1 + 4) by
      grind)
  have g₃ : agreesOn x d₃ d₁, x < 150021 ∨ x = 150026 ∨ x = 150028 ∨ x = 150030 ∨ 150037 ≤ x →
      x ≠ 150075 := fun x hx h75 => by
    grind
  obtain ⟨d₄, k₄, e₄, hk₄, o27, o33, o36, o34, o35, r₄, m₄⟩ := auto cHead3_exec (P := P) d₃
    e₃.wb_right (m₀ := m₀) (by rw [auto g₃, show d₁.nreg 150013 = h by grind])
  have b24 : d₄.nreg 150024 = C.topIdx := by
    grind
  have b25 : d₄.nreg 150025 = m₀ (MD + 1 + 4) := by
    grind
  have b91 : d₄.nreg 150091 = 1 := by
    grind
  -- the tour start
  obtain ⟨d₅, k₅, e₅, hk₅, o28, r₅⟩ : runs P W cS d₄ 5 d₅,
    d₅.nreg 150028 = C.sideS C.sideBeta ∧ keeps d₅ d₄ [150028] := by
    unfold cS Chazelle.Chain.sideS
    by_cases hb1 : d₄.nreg 150025 < d₄.nreg 150091
    · have hβ : C.sideBeta = false := by
        grind
      refine spec_ifLtN_true hb1 (spec_instr (Exec.subN e₄.wb_right _ _ _) fun _ => ⟨by omega, ?_,
        fun x hx => by grind⟩)
      grind
    · by_cases hb2 : d₄.nreg 150091 < d₄.nreg 150025
      · have hβ : C.sideBeta = false := by
          grind
        refine spec_ifLtN_false hb1 (spec_ifLtN_true hb2 (spec_instr (Exec.subN e₄.wb_right _ _ _)
          fun _ => ⟨by omega, ?_, fun x hx => by grind⟩))
        grind
      · have hβ : C.sideBeta = true := by
          grind
        refine spec_ifLtN_false hb1 (spec_ifLtN_false hb2 (spec_instr (Exec.copyN e₄.wb_right _ _)
          fun _ => ⟨by omega, ?_, fun x hx => by grind⟩))
        grind
  have e₆ := Exec.copyN (P := P) e₅.wb_right 50060 150021
  set d₆ := ({ d₅ with nreg := upd d₅.nreg 50060 (d₅.nreg 150021) } : Config) with hd₆
  obtain ⟨d₇, k₇, e₇, hk₇, fr₇, o63, -⟩ := auto NFLoc.cnt_exec (P := P) (n := P.n) d₆ e₆.wb_right (show HostAt d₆.nmem Hh H by
      rw [show d₆.nmem = d.nmem by
          show d₅.nmem = d.nmem
          rw [(auto exec_frameB e₅ (B := Bl [150028])).2.2.1, m₄, m₃, m₂, m₁], ← hHh]; exact hostAt_agree' (hHh ▸ S.hH) (by rw [hHh]; exact S.hHA)
        fun a ha => hm a ha)
    _ (by have := S.hHA; omega)
  have e₈ := Exec.copyN (P := P) e₇.wb_right 150026 50063
  set d₈ := ({ d₇ with nreg := upd d₇.nreg 150026 (d₇.nreg 50063) } : Config) with hd₈
  have g₈ : agreesOn x d₈ d₅, 150000 ≤ x → x ≠ 150026 := fun x hx h26 => by
    grind
  have ex : Exec P W cPre d d₈ (k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (1 + (k₇ + 1))))))) := by
    unfold cPre cCount
    exact e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈
  have gg : agreesOn x d₈ d₁, 150000 ≤ x → (x < 150021 ∨ x = 150030 ∨ 150037 ≤ x) → x ≠ 150075 →
      x ≠ 150076 → x ≠ 150033 → x ≠ 150034 → x ≠ 150035 → x ≠ 150036 → x ≠ 150027 := fun x h0 hx h1 h2 h3 h4 h5 h6 h7 => by
    rw [auto g₈ x, auto r₅ x, (show ∀ x, (x < 150021 ∨ x = 150026 ∨ x = 150028 ∨ x = 150030 ∨ 150037 ≤ x) →
      x ≠ 150075 → x ≠ 150076 → x ≠ 150027 → x ≠ 150033 → x ≠ 150034 → x ≠ 150035 →
      x ≠ 150036 → d₄.nreg x = d₁.nreg x by grind) x (by omega) h1 h2 h7 h3 h4 h5 h6]
  refine ⟨d₈, _, ex, by omega, ?_, auto exec_frameB⟩
  have k5 : agreesOn x d₈ d₄, 150000 ≤ x → x ≠ 150026 → x ≠ 150028 :=
    fun x h0 h1 h2 => by rw [g₈ x h0 h1, r₅ x h2]
  refine ⟨⟨by rw [auto k5, show d₄.nreg 150021 = Hh by
                  grind],
      by rw [auto k5, show d₄.nreg 150022 = C.s by
             grind],
      by rw [auto k5, show d₄.nreg 150023 = C.m by
             grind],
      by simp only [hd₈, upd, ↓reduceIte]; omega,
      by rw [auto g₈, o28],
      by rw [auto k5, show d₄.nreg 150029 = 2 * C.m by
             grind],
      by rw [auto k5, b91],
      by grind,
      by grind⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [auto k5, o27],
    by rw [auto k5, show d₄.nreg 150031 = 2 * C.m + 5 by
           grind],
    by rw [auto k5, show d₄.nreg 150032 = 2 * C.m + 6 by
           grind],
    by rw [auto k5, o33],
    by rw [auto k5, o34],
    by rw [auto k5, o35],
    by rw [auto k5, o36], ?_, ?_⟩
  all_goals first
    | (grind)
    | grind
    | skip

/-- The cost bound of the core. -/
def coreCost (K γ : ℕ) : ℕ := genCost K γ + K + 20000

attribute [grind =] coreCost

/-- **The core.** -/
theorem core_exec {emit : Stmt}
    {I : List Pc → Config → Prop} (hE : EmitOK P W emit A₀ (PcOK P C m₀ h γ) I K)
    {ps₀ : List Pc}
    (hD : ChainDescAt m₀ (MD + 1) P.sheared H C) (hMD : MD + 6 ≤ A₀) (hHh : m₀ (MD + 1) = Hh)
    (d : Config) (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀)
    (h00 : d.nreg 150000 = MD) (h01 : d.nreg 150001 = s.edge) (h02 : d.nreg 150002 = s.hgt)
    (h03 : d.nreg 150003 = e.edge) (h04 : d.nreg 150004 = e.hgt) (h09 : d.nreg 150009 = γ)
    (h13 : d.nreg 150013 = h) (h20 : d.nreg 150020 = mode) (hI : I ps₀ d)
    (hs : C.model.ProperPos P.sheared P.n s) (he : C.model.ProperPos P.sheared P.n e)
    (hs1 : s.edge < 2 * C.m + 7) (he1 : e.edge < 2 * C.m + 7)
    (hin : e.hgt = 0 ∨ C.model.InnerPt (C.model.pos P.sheared e))
    (hwt : C.model.arcWt (C.model.key P.sheared s) (C.model.key P.sheared e) ≤ γ) :
    ∃ d' k ps, Exec P W (core emit) d d' k ∧ k ≤ coreCost K γ ∧ I (ps₀ ++ ps) d' ∧
      ArcOK C P.sheared s e ps ∧ (∀ pc ∈ ps, PcOK P C m₀ h γ pc) ∧
      ps.length ≤ 2100 * (Nat.log 2 γ + 1) ∧ (sameBelow A₀ d'.nmem m₀) := by
  have_hWn
  have hlen := S.hlen
  obtain ⟨d₁, k₁, e₁, hk₁, R₁, fr₁⟩ := auto cPre_exec S hD hMD hHh d
  obtain ⟨d₂, k₂, e₂, hk₂, fr₂, i48, l48⟩ := auto decideS_exec S hD hMD hHh d₁ e₁.wb_right
  have hBd : ∀ r, 150000 ≤ r → r < 150044 → Bd r = false := by grind
  have R₂ : CoreRegs P C H Hh MD h γ mode s e m₀ d₂ := auto R₁.of_frame'
    _
    (by rwd [fr₂.1]; exact R₁.h90)
    (by rwd [fr₂.1]; exact R₁.chain.h91)
    (by rwd [fr₂.1]; exact R₁.h92)
    (by rwd [fr₂.1]; exact R₁.chain.h93)
    (by rwd [fr₂.1]; exact R₁.chain.h96)
  have hI₂ := hE.stable _ _ _ hI (fr₁.trans (FrameB.mono' fr₂ fun r hr => by
    unfold Scr at hr; unfold Bd; simp at hr ⊢; omega))
  have hpre : ∀ {d' : Config} {k : ℕ}, Exec P W (.ifLtN 150090 150048 (pcSE ;; emit)
      (general emit)) d₂ d' k → Exec P W (core emit) d d' (k₁ + (k₂ + k)) := fun ex => by
    unfold core; exact e₁ ;; e₂ ;; ex
  by_cases hsame : d₂.nreg 150090 < d₂.nreg 150048
  · -- the single piece `[s, e]`
    have hG : s.edge = e.edge ∧ C.model.key P.sheared s < C.model.key P.sheared e :=
      by grind
    have hpv : PcOK P C m₀ h γ (pSE s e) := pSE_ok hs he hs1 he1
      (wt_same _ _ hs he hG.1 hG.2)
    obtain ⟨d₃, k₃, e₃, hk₃, hR₃, fr₃, -⟩ := auto pcSE_exec (P := P) d₂ e₂.wb_right R₂.h01 R₂.h02
      R₂.h03 R₂.h04
    obtain ⟨d₄, k₄, e₄, hk₄, hI₄, -, mem₄⟩ := hE.run _ _ d₃ e₃.wb_right (auto hE.stable) hR₃ hpv
    refine ⟨d₄, _, [pSE s e], hpre (.ifLtN_true hsame (e₃ ;; e₄)), ?_, hI₄,
      arcOK_single hs he hs1 he1 rfl rfl, by grind⟩
    grind
  · obtain ⟨d₃, k₃, ps, e₃, hk₃, hI₃, arc, hok, hl, hm₃⟩ := auto general_exec S hE hD hMD hHh d₂ e₂.wb_right
      R₂ _ hI₂ hs he hs1 he1 fun hG => by
        have := i48.2 hG; rw [R₂.h90] at hsame; omega
    refine ⟨d₃, _, ps, hpre (.ifLtN_false hsame e₃), ?_, hI₃, arc, hok, hl, hm₃⟩
    grind
