module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBRegA
public import Chazelle.Core.DownPhaseDrvBPieces2
public import Chazelle.Core.DownPhaseDrvRHostSpec

/-!
# Down-phase base (D9), RAM: the host of a region

`hostS sH`: the host of region `r` into a fresh `HostAt` block (`r212022`, items `r212021`,
points `r212016`): the host RAM `sH` (`DrvR.HostRamSpec`) for `K > 0`, the whole walk `host0`
for `K = 0` (`hostS_exec`).  `HostOK`, `ExpOK`: the bodies of `HostRamSpec` and `ExpSpec`.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK
open BuildRam (FrameM FrameM.mono FrameM.trans FrameB.toM)
open DrvR (regHost)

@[expose] public section

variable {k κH r : ℕ}

/-- The body of `DrvR.HostRamSpec`. -/
def HostOK (sH : Stmt) (κH : ℕ) : Prop :=
  Chazelle.Core.DrvR.HostRamOn sH κH

theorem hostOK_of (h : DrvR.HostRamSpec) : ∃ sH κH, HostOK sH κH := h

/-- The body of `ExpSpec`. -/
def ExpOK (sE : Stmt) (κE : ℕ) : Prop :=
  ExpOn sE κE

theorem expOK_of (h : ExpSpec) : ∃ sE κE, ExpOK sE κE := h

/-- The host RAM call (`K > 0`). -/
def hostK (sH : Stmt) : Stmt :=
  block [.copyN 215000 210005, .copyN 215001 212014, .copyN 215002 212011] ;;
    sH ;; block [.copyN 212022 215010, .copyN 212021 215011, .copyN 212016 215012]

/-- **The host of the region.** -/
def hostS (sH : Stmt) : Stmt := .ifLtN 212001 212012 (hostK sH) host0


section exec

variable {P : Polygon} {W : ℕ}

/-- A register frame within band `bDownDrv` is a `bDownDrv` frame. -/
theorem frame21_of_B {B : ℕ → Bool} {c c' : Config}
    (hB : ∀ r, B r = true → bandOf r = bDownDrv) (hf : FrameB B c c') (hrr : c'.rreg = c.rreg) :
    Frame {bDownDrv} c c' k := by
  have_hA_7
  grind

/-- **The host of the region.** -/
theorem hostS_exec {sH : Stmt} (hH : HostOK sH κH) {E : BEnv} (hE : BGood E)
    (hr : r < E.K + 1) (c : Config) (hw : WordsBounded E.W c) (R : BRegs E c)
    (h14 : c.nreg 212014 = r) (hlow : ∀ a, a < E.B₂ → c.nmem a = E.m₀ a)
    (hA : E.B₂ ≤ c.nreg ALLOC) (hroom : c.nreg ALLOC + κH + 20 ≤ E.W) :
    ∃ c' k, ∃ H, Exec E.P E.W (hostS sH) c c' k ∧ k ≤ κH + 20 ∧
      HostAt c'.nmem (c'.nreg 212022) H ∧ HostWF E.P.n H ∧ c'.nreg 212021 = H.length ∧
      c'.nreg 212016 = (H.pts E.P.n).length ∧ E.pts r = wlist E.li (H.pts E.P.n) ∧
      c.nreg ALLOC ≤ c'.nreg 212022 ∧ c'.nreg 212022 + 3 * H.length + 1 ≤ c'.nreg ALLOC ∧
      (agreesOn q c' c, bandOf q = bDownDrv → (q < 215000 ∨ 216000 ≤ q) → q ≠ 212016 → q ≠ 212021 →
        q ≠ 212022 → q ≠ 212032 → q ≠ 212035) ∧
      Frame {bDownDrv} c c' k := by
  have hQn := hE.hQn
  have hn3 := hE.hn3
  rcases Nat.eq_zero_or_pos E.K with hK | hK
  · -- the whole walk
    obtain ⟨c', k, e, hk, v22, vA, hH0, v16, v21, hm, FM, F⟩ := auto host0_exec (P := E.P) c hw R.n
      R.c0 R.c1
    refine ⟨c', k + 2, [HostItem.run 0 (E.P.n - 1)], .ifLtN_false (by rw [R.c1, R.K, hK]; omega) e, by omega, by grind,
      fun it hit => ?_, by omega, ?_, ?_, by omega, by grind,
      by grind,
      by grind⟩
    · grind
    · grind [Host.pts, HostItem.pts]
    · rw [BGood.pts_zero hK, hQn]
  · -- the host RAM
    have_hr
    obtain ⟨c₁, k₁, e₁, hk₁, v0, v1, v2, g₁, m₁, rr₁⟩ : runsEq E.P E.W (block [.copyN 215000 210005, .copyN 215001 212014, .copyN 215002 212011]) c 3 c₁,
      c₁.nreg 215000 = E.H ∧ c₁.nreg 215001 = r ∧
        c₁.nreg 215002 = (if E.li then 1 else 0) ∧
        keeps c₁ c [215000, 215001, 215002] ∧
        c₁.nmem = c.nmem ∧ c₁.rreg = c.rreg := by
      exec_block
      refine ⟨rfl, ?_, ?_, ?_, fun q a b d => ?_, rfl, rfl⟩ <;> config_simp
      · exact R.h5
      · omega
      · exact R.li
      · simp [a, b, d]
    have_A₁
    have hNW : NFWithin c₁.nmem E.H (c₁.nreg ALLOC) E.N := by
      rw [A₁]
      exact (hE.hNF.transport (by grind)).mono hA
    have hLne := List.ne_nil_of_length_pos hK
    obtain ⟨c₂, k₂, e₂, hk₂, ⟨pk, pH⟩, F₂⟩ := auto hH E.P E.W c₁ e₁.wb_right
      ⟨hE.hG, hE.hWh, by grind,
        by rw [v2, ← hE.hli]; grind, E.L, E.E, hLne, hE.hok, hE.hperm, hE.hsort,
        hE.hdeg, by grind⟩
    have hp := pH E.L E.E hLne hE.hok hE.hperm hE.hsort (by rw [v0]; exact hNW.nfAt)
    rw [show decide (c₁.nreg 215002 = 1) = E.li by rw [v2]; cases E.li <;> simp, v1] at hp
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hp
    have w₂ := e₂.wb_right
    obtain ⟨c₃, k₃, e₃, hk₃, u22, u21, u16, g₃, m₃, rr₃⟩ : runsEq E.P E.W (block [.copyN 212022 215010, .copyN 212021 215011, .copyN 212016 215012]) c₂ 3 c₃,
      c₃.nreg 212022 = c₂.nreg 215010 ∧ c₃.nreg 212021 = c₂.nreg 215011 ∧
        c₃.nreg 212016 = c₂.nreg 215012 ∧
        keeps c₃ c₂ [212022, 212021, 212016] ∧
        c₃.nmem = c₂.nmem ∧ c₃.rreg = c₂.rreg := by
      exec_block <;> grind
    set H := regHost E.li E.P.sheared.n E.N r with hHd
    have hwf : HostWF E.Q.n H := by
      obtain ⟨-, -, -, -, -, -, -, hwf⟩ := DownMath.walk_rep ((hE.ctx hK).rc hr') hE.hli
      rw [hHd]; unfold regHost; split_ifs
      · omega
      · intro it hit; exact hwf it (List.mem_reverse.1 hit)
    have F₁ : Frame {bDownDrv} c c₁ k₁ := frame21_of_B
      (B := fun q => decide (q = 215000 ∨ q = 215001 ∨ q = 215002))
      (fun q h => by simp only [decide_eq_true_eq] at h; rcases h with h | h | h <;> subst h <;> rfl)
      (auto exec_frameB) rr₁
    have F₃ : Frame {bDownDrv} c₂ c₃ k₃ := frame21_of_B
      (B := fun q => decide (q = 212022 ∨ q = 212021 ∨ q = 212016))
      (fun q h => by simp only [decide_eq_true_eq] at h; rcases h with h | h | h <;> subst h <;> rfl)
      (auto exec_frameB) rr₃
    have F := (F₁.trans (F₂.trans F₃))
    simp only [Finset.union_self] at F
    have A₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := auto g₃
    have hk₂' : k₂ ≤ κH := hk₂
    refine ⟨c₃, _, H, .ifLtN_true (by rw [R.c1, R.K]; omega) (e₁ ;; e₂ ;; e₃), by omega, by rw [u22, m₃]; omega, by rw [← hQn]; omega,
      by omega, by rw [u16, hb5, hQn], ?_, by omega,
      by omega, fun q hq1 hq2 a b d _ _ => ?_, auto F.mono⟩
    · rw [BGood.pts_pos hK, hHd]; unfold regPts; rw [hQn]
    · rwd [auto g₃ q, pk q hq1 hq2, g₁]
