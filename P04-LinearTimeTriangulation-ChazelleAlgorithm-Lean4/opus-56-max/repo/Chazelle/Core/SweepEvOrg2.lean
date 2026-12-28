module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvOrg

/-!
# The sweep (WP-D), stages 2–3: the end of a chord of `N₂` on the RAM, part 2 (the class)

After `orgHead`, `orgCls` classifies the (normalised) end position `(oE, oC)` of the model of `C₂`:
class `2` if its point `a` is not on `C₂` (a box wall), class `1` if `a` is on `C₂`, is neither the
shared vertex nor the top of `C₂`, and is not above the top of `C₁` (then the symbolic point of `a`
is in `oSym`), class `0` otherwise.  The tests: the walk edge (`pos_mem_set_iff`), the vertex index
`sideIdx (e - 6)` at height code `0` (`orgIdx`), and one sign-kernel height test against the top of
`C₁` (`orgHt`).

Fixed registers (`OrgK`): `2 m₂` (`sw 640`), `m₂` (`641`), the top index of `C₂` (`642`), the tour
start `sideS` of `C₂` (`643`), `2 m₂ + 6` (`644`), the symbolic point of the top of `C₁`
(`645 … 647`).
-/

namespace Chazelle.Core.SweepEv

open Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

/-! ## Fixed registers -/

variable {J : Merge.Junction}

def c2m : ℕ := sw 640
def cm : ℕ := sw 641
def cTop : ℕ := sw 642
def cS : ℕ := sw 643
def c2m6 : ℕ := sw 644
def cT1 : ℕ := sw 645
/-- The bit of the height test (an oracle register). -/
def oHb : ℕ := 50900

attribute [grind =] c2m cm cTop cS c2m6 cT1 oHb

/-- The constants of the classification. -/
structure OrgK (P : Polygon) (J : Merge.Junction) (c : Config) : Prop where
  m2 : c.nreg c2m = 2 * J.right.m
  m1 : c.nreg cm = J.right.m
  top : c.nreg cTop = J.right.topIdx
  s : c.nreg cS = J.right.sideS J.right.sideBeta
  m26 : c.nreg c2m6 = 2 * J.right.m + 6
  t1 : ∃ s : SymPt, c.SymPtIn cT1 s ∧ s.Lt P.n ∧ s.eval P.sheared = J.left.top

theorem OrgK.fix {P : Polygon} {W : ℕ} {c₀ c : Config} (h : OrgK P J c₀)
    (hI : IInv W c₀ c) : OrgK P J c := by
  have k : ∀ i, 640 ≤ i → i ≤ 647 → c.nreg (sw i) = c₀.nreg (sw i) := fun i h1 h2 =>
    auto hI.hin
  obtain ⟨a, b, d, e, f, s, hs, hl, he⟩ := h
  refine ⟨by grind, by grind,
    by grind, by grind,
    by grind, s, ?_, hl, he⟩
  exact auto symPtIn_transport hs _
    (auto k 646) (auto k 647)

/-! ## Exact executions as run steps -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (hI : IInv W c₀ c)
include hI

/-- An execution changing only scratch registers (listed) is a run step. -/
theorem irs_of_out {s : Stmt} {c' : Config} {k K : ℕ} {L : List ℕ}
    (ex : Exec P W s c c' k) (hk : k ≤ K) (ho : Out c c' L) (hL : ∀ r ∈ L, IScr r) :
    IRS P W c₀ s c K (fun c'' => c'' = c') := by
  obtain ⟨hr, hrr, hm, hrm, hout⟩ := ho
  have hA := hr ALLOC fun h => alloc_not_scr (hL _ h)
  exact auto IRS.ofExec hI ex hk _ hrr
    _ hrm hout _ _ rfl

/-! ## The vertex index -/

def oU : ℕ := sw 2232

attribute [grind =] oU

/-- `oJ := sideE m ((S + (e - 6)) mod 2m)`, without words above `2m`. -/
def orgIdx : Stmt :=
  block [.subN oT oE K6, .subN oU c2m cS] ;;
    .ifLtN oT oU (.instr (.addN oT oT cS)) (.instr (.subN oT oT oU)) ;;
      condSub oT oT c2m ;;
        .ifLtN cm oT (.instr (.subN oJ c2m oT)) (.instr (.copyN oJ oT))

theorem orgIdx_irs (hK : Consts c) (hO : OrgK P J c)
    (h6 : 6 ≤ c.nreg oE) (he : c.nreg oE ≤ 2 * J.right.m + 6) (hWm : 2 * J.right.m + 7 ≤ W) :
    IRS P W c₀ orgIdx c 12 (fun c' => c'.nmem = c.nmem ∧
      c'.nreg oJ = J.right.sideIdx J.right.sideBeta (c.nreg oE - 6) ∧
      keeps c' c [oT, oU, oJ]) := by
  obtain ⟨-, -, k6, -⟩ := hK
  obtain ⟨m2, m1, -, hS, -, -⟩ := hO
  have hSle := J.right.sideS_lt J.right.sideBeta
  have hm := J.right.one_le
  set i := c.nreg oE - 6 with hi
  set S := J.right.sideS J.right.sideBeta with hSdef
  set m := J.right.m with hmdef
  -- the block
  have eS : c.nreg 240643 = S := hS
  have eE : c.nreg 242210 = c.nreg oE := rfl
  refine (IRS.seq (K₂ := 10) (IRS.block [.subN oT oE K6, .subN oU c2m cS] hI (by
      simp only [okB, okI, oT, oU, sw]
      grind)) ?_).mono (by simp) fun _ h => h
  rintro c₁ hI₁ - - rfl
  set c₁ := { c with nreg := regB c.nmem [.subN oT oE K6, .subN oU c2m cS] c.nreg }
    with hc₁
  have v1 : c₁.nreg oT = i := by
    show regB c.nmem [.subN oT oE K6, .subN oU c2m cS] c.nreg oT = i
    simp_regB
  have v2 : c₁.nreg oU = 2 * m - S := by
    show regB c.nmem [.subN oT oE K6, .subN oU c2m cS] c.nreg oU = 2 * m - S
    simp_regB
  have o1 : keeps c₁ c [oT, oU] := fun r h1 h2 => by
    simp only [hc₁, regB, regI, upd]; grind
  have c1S : c₁.nreg cS = S := by grind
  -- the sum modulo `2m`, at most `2m`
  refine IRS.seq (K₂ := 7) (show IRS P W c₀ (.ifLtN oT oU (.instr (.addN oT oT cS)) (.instr (.subN oT oT oU))) c₁ 3
      (fun c' => c'.nmem = c₁.nmem ∧ c'.nreg oT ≤ 2 * m ∧
        (c'.nreg oT) % (2 * m) = (S + i) % (2 * m) ∧ keeps c' c₁ [oT]) by
      by_cases hlt : c₁.nreg oT < c₁.nreg oU
      · rw [v1, v2] at hlt
        refine (IRS.ifT (by omega) (auto IRS.reg hI₁
          _ (auto Exec.addN hI₁.hw oT oT cS))).mono (by omega) ?_
        rintro c' rfl
        grind
      · rw [v1, v2] at hlt
        refine (IRS.ifF (by omega) (auto IRS.reg hI₁
          _ (Exec.subN hI₁.hw oT oT oU))).mono (by omega) ?_
        rintro c' rfl
        simp only [upd_same, v1, v2]
        refine ⟨by simp, by omega, ?_, by grind⟩
        rw [show S + i = (i - (2 * m - S)) + 2 * m by omega, Nat.add_mod_right]) ?_ |>.mono (by omega) fun _ h => h
  rintro c₂ hI₂ - - ⟨hm₂, hle₂, hmod₂, k₂⟩
  have c2m2 : c₂.nreg c2m = 2 * m := by
    grind
  obtain ⟨c₃, k₃, hk₃, e₃, v₃, o₃⟩ := condSub_exec (P := P) hI₂.hw oT oT c2m
  refine IRS.seq (K₂ := 3) (irs_of_out hI₂ e₃ (show k₃ ≤ 3 by omega) o₃
    fun r hr => by simp at hr; subst hr; exact iscr_sw (by simp [oT, sw]) (by simp [oT, sw])) ?_ |>.mono
    (by omega) fun _ h => h
  rintro c₄ hI₄ - - hc4
  subst hc4
  have v3 : c₄.nreg oT = (S + i) % (2 * m) := by
    rw [v₃, c2m2, ← hmod₂]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show c₂.nreg oT = 2 * m by omega, Nat.mod_self]; omega
  have c3m : c₄.nreg c2m = 2 * m := by rwd [o₃.1, c2m2]
  have c3m1 : c₄.nreg cm = m := by
    rwd [o₃.1, k₂,
      o1, m1]
  by_cases hlt : c₄.nreg cm < c₄.nreg oT
  · refine (IRS.ifT hlt (IRS.reg hI₄ ((by grind))
      (Exec.subN hI₄.hw oJ c2m oT))).mono (by omega) ?_
    rintro c' rfl
    refine ⟨by rw [o₃.2.2.1, hm₂], ?_, fun r h1 h2 h3 => ?_⟩
    · grind [Chain.sideIdx]
    · simp only
      rw [auto upd_other, auto o₃.1 r, k₂ r h1, o1 r h1 h2]
  · refine (IRS.ifF hlt (IRS.reg hI₄ ((by grind))
      (Exec.copyN hI₄.hw oJ oT))).mono (by omega) ?_
    rintro c' rfl
    refine ⟨by rw [o₃.2.2.1, hm₂], ?_, fun r h1 h2 h3 => ?_⟩
    · grind [Chain.sideIdx]
    · simp only
      rw [auto upd_other, auto o₃.1 r, k₂ r h1, o1 r h1 h2]
