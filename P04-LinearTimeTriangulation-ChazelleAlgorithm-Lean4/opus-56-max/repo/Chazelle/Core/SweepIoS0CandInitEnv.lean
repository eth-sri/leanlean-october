module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandInitBlk

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (environment)

`IE`: the environment of the initialisation (`AEnv` at the entry configuration `c₀` and the
outputs of stages 2 and 3, `OD`).  Facts at a run configuration (`IE.fix`, `IE.odc`, `IE.nw`),
the binary search (`LSBody`, `IE.search`) and the origin of a stop record (`stOrg_irs`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Programs SweepRam Sweep SweepEv

@[expose] public section

variable {k κL kind b : ℕ}

/-- The body of `LSearchSpec` for the program `lsearch` and the constant `κ`. -/
def LSBody (lsearch : Stmt) (κ : ℕ) : Prop :=
  ∀ (P : Polygon) (W : ℕ) (J : Merge.Junction) (c₀ c : Config),
    IInv W c₀ c → Consts c₀ → ChainCtx P W c (sw 2) J.whole →
    (∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j) →
    c.nreg TBR + c.nreg TLR ≤ c.nreg ALLOC →
    c.nreg (sw 301) < 2 ^ c.nreg TLR →
    c.nreg (sw 300) + 7 * c.nreg (sw 301) ≤ c.nreg ALLOC →
    c.nreg (sw 40) < J.whole.model.W.n →
    (∀ j, j < c.nreg (sw 301) → P.PosW J (c.nmem (c.nreg (sw 300) + 7 * j))
      (c.nmem (c.nreg (sw 300) + 7 * j + 1))) →
    P.PosW J (c.nreg lsxE) (c.nreg lsxH) →
    (∀ i j, i ≤ j → j < c.nreg (sw 301) →
      lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ j →
      lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ i) →
    c.nreg ALLOC + κ * (c.nreg TLR + 1) ≤ W →
    IRS P W c₀ lsearch c (κ * (c.nreg TLR + 1)) (fun c' =>
      c'.nreg lsI ≤ c.nreg (sw 301) ∧
      (∀ j, j < c'.nreg lsI →
        lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ j) ∧
      (∀ j, c'.nreg lsI ≤ j → j < c.nreg (sw 301) →
        ¬ lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ j) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

/-- **The environment of the initialisation.** -/
structure IE (P : Polygon) (W : ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop)
    (J : Merge.Junction) (H : Host) (N₁ N₂ : NF) (Eb : ℕ) (c₀ : Config)
    (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop where
  hA : AEnv P W X Ok J H N₁ N₂ Eb c₀
  od : OD P J N₂ c₀.nmem (rd c₀ bSweep 200) (rd c₀ bSweep 201) (rd c₀ bSweep 300)
    (rd c₀ bSweep 301) (rd c₀ bSweep 302) rs ls

section env

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {Eb : ℕ} {c₀ c : Config} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}

theorem IE.fix (_e : IE P W X Ok J H N₁ N₂ Eb c₀ rs ls) (hI : IInv W c₀ c)
    (hk : k < 700) : c.nreg (sw k) = c₀.nreg (sw k) :=
  auto hI.hin

section
variable (e : IE P W X Ok J H N₁ N₂ Eb c₀ rs ls)
include e

/-- The outputs of stages 2 and 3 at a run configuration. -/
theorem IE.odc {m : ℕ → ℕ}
    (hm : sameBelow (c₀.nreg ALLOC) m c₀.nmem) :
    OD P J N₂ m (rd c₀ bSweep 200) (rd c₀ bSweep 201) (rd c₀ bSweep 300)
      (rd c₀ bSweep 301) (rd c₀ bSweep 302) rs ls :=
  e.od.congr hm e.hA.hstops e.hA.hlog e.hA.htabw

theorem IE.st0 :
    c₀.nreg (sw 40) = gW J ∧ c₀.nreg (sw 41) = cstR J 1 ∧
      c₀.nreg (sw 34) = 2 * J.right.m + 7 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, -, -, h34, -⟩ := e.hA.hst
  grind [cstR, gW]

theorem IE.nw (hI : IInv W c₀ c) :
    NFWithin c.nmem (c.nreg (sw 4)) (c.nreg ALLOC) N₂ := by
  rw [auto e.fix]
  have hE := e.hA.hE
  exact (e.hA.hN₂.transport fun a ha => auto hI.hm a).mono (hE.trans hI.hA)

end

theorem ini_gW_lt_nat (J : Merge.Junction) : gW J < J.whole.model.W.n := by
  exact_mod_cast gW_lt J

/-- **The binary search** for the key `(lsxE, lsxH)` at a run configuration. -/
theorem IE.search {lsS : Stmt} (hls : LSBody lsS κL)
    (e : IE P W X Ok J H N₁ N₂ Eb c₀ rs ls) (hI : IInv W c₀ c)
    (hx : P.PosW J (c.nreg lsxE) (c.nreg lsxH))
    (hroom : c.nreg ALLOC + κL * (c₀.nreg TLR + 1) ≤ W) :
    IRS P W c₀ lsS c (κL * (c₀.nreg TLR + 1)) (fun c' =>
      (∀ j, j < c'.nreg lsI → lsPr P J c.nmem (c₀.nreg (sw 300)) (gW J)
        ⟨c.nreg lsxE, c.nreg lsxH⟩ j) ∧
      (∀ j, c'.nreg lsI ≤ j → j < c₀.nreg (sw 301) → ¬ lsPr P J c.nmem (c₀.nreg (sw 300)) (gW J)
        ⟨c.nreg lsxE, c.nreg lsxH⟩ j) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hA := e.hA
  have f300 := auto e.fix hI (k := 300)
  have f301 := auto e.fix hI (k := 301)
  have f40 := auto e.fix hI (k := 40)
  have fTB : c.nreg TBR = c₀.nreg TBR := auto e.fix
  have fTL : c.nreg TLR = c₀.nreg TLR := auto e.fix
  have g40 := e.st0.1
  have od := e.odc (hI.hm)
  have hbig := hA.hbigE
  simp only [rd_sw] at hbig od
  have hlog := hA.hlog
  have hTW := hA.hTW
  have h := auto hls P W J c₀ c hI hA.hK (hA.ctxW hI)
    (fun j hj => by
      rwd [fTB, hI.hm]
      rw [fTL] at hj; exact hA.htab j hj)
    (by rw [fTB, fTL]; exact hTW.trans hI.hA)
    _
    (by rw [f300, f301]; exact hlog.trans hI.hA)
    (by grind [ini_gW_lt_nat])
    (fun j hj => by rw [f300]; rw [f301] at hj; exact od.logW hj)
    hx
    (by rw [f300, f301, f40, g40]; exact od.down rfl _)
  rw [fTL, f300, f301, f40, g40] at h
  exact auto h.mono

set_option hygiene false

local macro "simp_regB_3" : tactic => `(tactic| (
    simp only [regB, regI, upd_same, upd_other _ _ _ nE.symm]))

/-- **The origin position of a stop record** by its kind. -/
theorem stOrg_irs (e : IE P W X Ok J H N₁ N₂ Eb c₀ rs ls) (hI : IInv W c₀ c)
    (hk1 : c.nreg ipK = kind) (hk2 : c.nreg ipKk = k) (hb : c.nreg ipS = sOf b)
    (hkind : kind ≤ 2) (hkk : kind = 1 → k < N₂.nChords) (hroom : c.nreg ALLOC + 11110 ≤ W) :
    IRS P W c₀ stOrg c 11110 (fun c' =>
      c'.nreg ipE = (stopPos P J N₂ kind k b).edge ∧ c'.nreg ipH = (stopPos P J N₂ kind k b).hgt ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → (r < sw 2200 ∨ sw 2217 < r) → r ≠ ipE → r ≠ ipH →
        r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hK := e.hA.hK.fix hI
  obtain ⟨k0, k1, k6, -, -, k2, -⟩ := hK
  have h41 := (e.fix hI (by norm_num)).trans e.st0.2.1
  have nE : ipH ≠ ipE := by grind
  unfold stOrg
  by_cases c0 : kind = 0
  · refine (IRS.ifT (by omega) (IRS.block _ hI ?_)).mono
      (by norm_num) ?_
    · simp [okB, okI, ipE, ipH, sw, IScr]
    · rintro c' rfl
      refine ⟨?_, ?_, fun r _ _ h1 h2 _ => ?_, le_rfl, by grind⟩
      · simp_regB_3
        grind [stopPos]
      · simp only [regB, regI, upd_same]
        unfold stopPos; grind
      · simp_regB
  refine (IRS.ifF (K := 11108) (by omega) ?_).mono (by norm_num) fun _ h => h
  by_cases c1 : kind = 1
  · subst c1
    refine (IRS.ifT (K := 11104) (by omega) ?_).mono (by norm_num) fun _ h => h
    refine IRS.seq (K₂ := 11102) (IRS.block [.copyN oK ipKk, .copyN oS ipS] hI ?_) ?_
    · simp [okB, okI, oK, oS, sw, IScr]
    rintro c₁ hI₁ hA₁ hA₁' rfl
    have v1 : ∀ r, r ≠ oK → r ≠ oS → regB c.nmem [.copyN oK ipKk, .copyN oS ipS] c.nreg r =
        c.nreg r := fun r h1 h2 => by
      simp_regB_2
    have vK : regB c.nmem [.copyN oK ipKk, .copyN oS ipS] c.nreg oK = k := by
      simp_regB_2
    have vS : regB c.nmem [.copyN oK ipKk, .copyN oS ipS] c.nreg oS = sOf b := by
      simp_regB_2
    refine IRS.seq (K₂ := 2) (auto orgHead_irs hI₁ e.hA.hK (e.hA.ctxR hI₁)
      e.hA.hNF₂ (e.nw hI₁)) ?_
    rintro c₂ hI₂ hA₂ hA₂' ⟨-, -, -, -, vE, vC, -, -, fr₂, hAl₂, hm₂⟩
    simp only at vE vC fr₂ hAl₂ hm₂
    rw [vK, vS] at vE vC
    rw [auto v1] at hAl₂ hm₂
    refine (IRS.block [.copyN ipE oE, .copyN ipH oC] hI₂ ?_).mono le_rfl ?_
    · simp [okB, okI, ipE, ipH, sw, IScr]
    rintro c' rfl
    refine ⟨?_, ?_, fun r hr h1 h2 h3 h4 => ?_, ?_, fun a ha => ?_⟩
    · simp_regB_3
      rw [vE]; unfold stopPos; simp
    · simp only [regB, regI, upd_same,
        upd_other _ _ _ (show oC ≠ ipE by unfold oC ipE sw; omega)]
      rw [vC]; unfold stopPos; simp
    · simp only [regB, regI]
      rw [auto upd_other, auto upd_other, auto fr₂ r,
        auto v1 r]
    · simp only [regB, regI]
      rw [auto upd_other,
        auto upd_other]
      omega
    · exact hm₂ a ha
  · have c2 : kind = 2 := by omega
    refine (IRS.ifF (by omega) (IRS.block _ hI ?_)).mono
      (by norm_num) ?_
    · simp [okB, okI, ipE, ipH, sw, IScr]
    · rintro c' rfl
      refine ⟨?_, ?_, fun r _ _ h1 h2 _ => ?_, le_rfl, by grind⟩
      · simp_regB_3
        grind [stopPos]
      · simp only [regB, regI, upd_same]
        unfold stopPos; grind
      · simp_regB
