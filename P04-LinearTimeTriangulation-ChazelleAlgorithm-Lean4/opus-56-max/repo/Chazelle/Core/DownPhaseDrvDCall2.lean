module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvDCall
public import Chazelle.Core.ShearInv
public import Chazelle.Core.FactsFullDegInt

/-!
# Down-phase restoration rounds (D8), part 8: one call of the splitting step

**`call_step`**: on a region `r` with more than `4` exit chords, `callS sF` calls the splitting
step (`FindOK`, complete since the full interior maps have degree `≤ 4`), appends the sound chord
`t` it returns, and writes the buckets of the two ends of `t` (two arc scans), within the
relative frame `Restore.RF drvBands B₀`.
-/

namespace Chazelle.Core.DrvD

open Programs SignK BuildRam

@[expose] public section

/-! ## Frames -/

variable {r A₀ k q : ℕ} {B : ℕ → Bool} {c c' c₀ : Config} {m bk bk' : ℕ → ℕ} {Q : Polygon}

/-- A register is written by the rounds: a band of `drvBands`, not the allocator. -/
def InDrv (B : ℕ → Bool) : Prop := ∀ r, B r = true → bandOf r ∈ DrvR.drvBands ∧ r ≠ ALLOC

theorem mem_drvBands (h1 : 10000 ≤ r) (h2 : r < 230000) : bandOf r ∈ DrvR.drvBands := by
  grind

section
variable (hB : InDrv B)
include hB

theorem rf_of_frameM
    (h : FrameM B c c') (hm : sameBelow A₀ c'.nmem c.nmem) :
    Restore.RF DrvR.drvBands A₀ c c' k := by
  have hnot : ∀ r, bandOf r ∉ DrvR.drvBands → B r = false := fun r hr => by
    cases h' : B r
    · rfl
    · exact absurd (hB r h').1 hr
  grind [Restore.RF]

theorem rf_of_frameB
    (h : FrameB B c c') : Restore.RF DrvR.drvBands A₀ c c' k :=
  auto rf_of_frameM hB (BuildRam.FrameB.toM h)

end

theorem inDrv_eq (h1 : 10000 ≤ q) (h2 : q < 230000) (hq : q ≠ ALLOC) :
    InDrv (fun r => decide (r = q)) := by
  grind [InDrv]

theorem inDrv_arg : InDrv (fun r => decide (81000 ≤ r ∧ r ≤ 81006)) := by
  grind [InDrv]

theorem find_bands : restoreBands ∪ DrvR.ioBandsD ⊆ DrvR.drvBands := by decide

/-- The splitting step keeps the registers of `bDownDrv` and `coreReg 1`. -/
theorem find_keeps (h : Frame (restoreBands ∪ DrvR.ioBandsD) c c' k)
 (hq : (210000 ≤ q ∧ q < 220000) ∨ q = 230001) : c'.nreg q = c.nreg q := by
  refine h.1 q ?_ (by grind)
  have : bandOf q = 21 ∨ bandOf q = 23 := by grind
  rcases this with h' | h' <;> rw [h'] <;> decide

/-! ## The facts of the environment -/

namespace REnv

variable (E : REnv)

theorem hQ (hG : E.P.GoodEnv) : E.Q.Simple := (shearInvariance E.P.epsOf E.P).1 hG.1

theorem hGM (hG : E.P.GoodEnv) : E.M.GoodModel := Or.inr ⟨E.Q, E.hQ hG, rfl⟩

theorem nRegions_N : E.N.nRegions = E.R := by
  simp [NF.nRegions, BuildNF.buildNF, REnv.R]

end REnv

theorem RGood.hNF {E : REnv} (hE : RGood E c₀) : E.M.IsNF E.Q E.N :=
  (BuildNF.isNF_goodModel (E.hGM hE.hG) hE.hok hE.hperm hE.hsort).1

theorem desc_one {B : ℕ} (h : ModelDescAt m B Q Q.interiorModel) :
    m B = 1 := by
  rcases h with ⟨-, H, C, -, hC⟩ | ⟨h1, -⟩
  · exact absurd hC.symm (Restore.chainModel_ne_interior C Q)
  omega

/-- **The buckets after appending a chord.** -/
theorem BktOK.snoc {M : Model} {N : NF} {newL : List (ℕ × (ℕ × ℕ × ℕ))}
 {t : ℕ × ℕ × ℕ} (h : BktOK M Q N newL bk)
    (hold : sameBelow (2 * newL.length) bk' bk)
    (h0 : ScanFound M Q N r (endPos t 0) (bk' (2 * newL.length)))
    (h1 : ScanFound M Q N r (endPos t 1) (bk' (2 * newL.length + 1))) :
    BktOK M Q N (newL ++ [(r, t)]) bk' := by
  have hg : ∀ q, q < 2 * (newL ++ [(r, t)]).length →
      (q < 2 * newL.length ∧ (newL ++ [(r, t)]).getD (q / 2) dflt = newL.getD (q / 2) dflt) ∨
      ((newL ++ [(r, t)]).getD (q / 2) dflt = (r, t) ∧
        (q = 2 * newL.length ∨ q = 2 * newL.length + 1)) := by
    grind
  constructor
  · intro q hq
    rcases hg q hq with ⟨hl, he⟩ | ⟨he, hq'⟩
    · rw [he, hold q hl]; exact h.key q hl
    · rw [he]
      rcases hq' with rfl | rfl
      · rw [show 2 * newL.length % 2 = 0 by omega]; exact h0.1
      · rw [show (2 * newL.length + 1) % 2 = 1 by omega]; exact h1.1
  · intro q hq
    rcases hg q hq with ⟨hl, he⟩ | ⟨he, hq'⟩
    · rw [he, hold q hl]; exact h.arc q hl
    · rw [he]
      rcases hq' with rfl | rfl
      · exact h0.2
      · exact h1.2
