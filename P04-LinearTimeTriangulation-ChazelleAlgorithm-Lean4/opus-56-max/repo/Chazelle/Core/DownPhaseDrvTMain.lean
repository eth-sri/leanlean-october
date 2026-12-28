module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTRun

/-!
# Down-phase transition (D2): `DrvR.TransSpec`

**`transSpec_of`**: for every count function `cnt` satisfying the transition count condition
`TransCnt` (the conclusion of `DownMath.cnt_trans`), the procedure `transS` meets the transition
contract `DrvR.TransSpec X cnt` of the down-phase driver (for every up-phase context `X`; the
transition does not use it).  **`transSpec`**: the instance `cnt = DownMath.cnt A B`, `1 ≤ A`.

From the canonical normal form `N` of the top chain (handle in `coreReg 2`): the `LeftInside`
bit (`orientT`), the inner-side shift (`c0S`), the filter (`filtS`, the list `transL` of the
pieces of the chords, `trans_math`), the build with its event list (`buildT`), and the
registers `1 … 5` of `bDownDrv` (`finT`) give the level invariant `Inv(p)`:
(I1) and (I2) from `Trans.transition`, (I3) from Lemma 2.3 (`DownMath.trans_count`).
-/

namespace Chazelle.Core.DrvT

open Programs BuildRam
open SortL (seg)

@[expose] public section

variable {A b k r lo : ℕ} {X : MemCtx}

/-- **The count condition of the transition** (the conclusion of `DownMath.cnt_trans` at
`p = topGrade n`). -/
def TransCnt (cnt : ℕ → ℕ) : Prop :=
  ∀ n K K₀, n - 1 ≤ 2 ^ topGrade n →
    K₀ * (gradeGran (topGrade n) + 1) ≤ 840 * (2 * (n - 1) + 1) → K ≤ K₀ →
      K * 2 ^ Cost.ceilBeta (topGrade n) ≤
        cnt (topGrade n) * (2 ^ topGrade n + 2 ^ Cost.ceilBeta (topGrade n))

/-- The count of the driver satisfies the condition. -/
theorem transCnt_cnt (hA : 1 ≤ A) (B : ℕ) : TransCnt (DownMath.cnt A B) :=
  fun _ _ _ hn hK₀ hK => DownMath.cnt_trans hA B hn hK₀ hK

theorem mem_drvBands : b ∈ DrvR.drvBands ↔ 1 ≤ b ∧ b ≤ 24 ∧ b ≠ 23 := by
  grind

/-- A frame of the driver's bands from a write-set frame not touching the allocator. -/
theorem frame_drv {B : ℕ → Bool} {c c' : Config} (F : FrameM B c c')
    (hB : ∀ r, B r = true → bandOf r ∈ DrvR.drvBands) (hA : B ALLOC = false)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) : Frame DrvR.drvBands c c' k := by
  grind

theorem band_of_range (h1 : 10000 * lo ≤ r) (h2 : r < 10000 * lo + 10000) :
    bandOf r = lo := by
  grind

section exec

variable {P : Polygon} {W : ℕ}

/-- The `LeftInside` bit as a register value. -/
theorem bit_eq {p : Prop} [Decidable p] (hb : b ≤ 1) (h : b = 1 ↔ p) :
    b = if decide p then 1 else 0 := by
  grind

set_option maxHeartbeats 8000000 in
/-- **The transition meets its contract**, for every count function satisfying the
transition count condition. -/
theorem transSpec_of {cnt : ℕ → ℕ} (hcnt : TransCnt cnt) :
    DrvR.TransSpec X cnt := by
  classical
  refine ⟨transS, κT, fun P W c hw hpre hroom => ?_⟩
  obtain ⟨hE, C, N, hC, hNr, hN⟩ := hpre
  obtain ⟨hG, hW3, hWh, -⟩ := hE
  replace hroom : c.nreg ALLOC + κT * (P.n + 1) ≤ W := hroom
  have_hQ
  have_hn
  have hCm : C.m = P.n - 1 := by have := hC.2.2; omega
  set li := decide P.sheared.LeftInside with hli_def
  have hli : li = true ↔ P.sheared.LeftInside := decide_eq_true_iff
  -- the math
  obtain ⟨hok, hdeg, hwt, hlen, hcount⟩ := auto trans_math
  set L := transL li P.n (c0 C li) N.triplesOf with hL
  set K₀ := N.chords.length with hK₀
  rw [show (N.F C.model P.sheared).ncard = K₀ from ncard_F hN.1.2.1] at hlen hcount
  have hcost := trans_cost_le (by have := hQ.1; omega) hlen hcount
  set A := c.nreg ALLOC with hA
  -- 1. the bit
  obtain ⟨c₁, k₁, e₁, hk₁, b1, b2, F₁, m₁⟩ := orientT_exec hG hW3 c hw
  have hb₁ : c₁.nreg 190001 = if li then 1 else 0 := bit_eq b1 b2
  have hA₁ : c₁.nreg ALLOC = A := by grind
  -- 2. the shift
  obtain ⟨c₂, k₂, e₂, hk₂, v10, v14, v15, v16, v01, F₂, m₂⟩ :=
    auto c0S_exec hG hWh hC c₁ e₁.wb_right
  have hA₂ : c₂.nreg ALLOC = A := by grind
  have hcore₂ : c₂.nreg 230002 = c.nreg (coreReg 2) := by
    grind
  have hNr₂ : Robust (c₂.nreg ALLOC) c₂.nmem (fun m => NFAt m (c₂.nreg 230002) N) := by
    grind [Robust]
  -- 3. the filter
  obtain ⟨c₃, k₃, e₃, hk₃, hk₃', f21, f22, f36, f99, fCL, fD0, fD1, fmem, fg, frr, frm, fo⟩ :=
    filtS_exec c₂ e₂.wb_right (n := P.n) (c₀ := c0 C li) hNr₂ v01 (by omega)
      v14 (by omega) v16 (by omega)
  rw [hA₂] at f21 f22 f99 fCL fD0 fD1 fmem
  -- 4. the inputs of the build
  obtain ⟨c₄, k₄, e₄, hk₄, s0, s1, s2, F₄, m₄⟩ := setB_exec (P := P) c₃ e₃.wb_right
  have hA₄ : c₄.nreg ALLOC = A + 6 + 3 * K₀ := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, ⟨E, hperm, hsort, hE1, hE2, hNB⟩, g₅, F₅⟩ :=
    buildT_exec hG hWh c₄ e₄.wb_right (D := A)
      (B := A + 6) (by grind [ModelDescWF])
      (by grind [ModelDescAt]) (auto Or.inr) hok (by grind) (by omega)
      (by omega) (by omega) (by grind)
      (by omega)
  -- 6. the registers of the driver
  obtain ⟨c₆, k₆, e₆, hk₆, w1, w2, w3, w4, w5, F₆, m₆⟩ := finT_exec (P := P) c₅ e₅.wb_right
  have hA₆ : c₆.nreg ALLOC = c₅.nreg ALLOC := auto F₆.1
  have h5 : agreesOn r c₅ c₄, 190021 ≤ r → r ≤ 190036 := fun r h1 h2 =>
    auto g₅ r (by rw [band_of_range (lo := 19) (by omega) (by omega)]; simp [bBuild, bSort, bSign])
  have r3 : c₆.nreg 210003 = L.length := by
    rwd [w3, h5, F₄.1, f36]
  have hA₅ := F₅.2.2.2.2.2.1
  have hlow₅ : sameBelow (c₄.nreg ALLOC) c₆.nmem c₃.nmem := fun a ha => by
    grind
  refine ⟨c₆, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + k₆)))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, ?_, ?_, ?_⟩
  · -- the cost
    show _ ≤ κT * (P.n + 1)
    omega
  · -- the invariant `Inv(p)`
    show c₆.nreg 210001 + 6 ≤ c₆.nreg ALLOC ∧ _
    refine ⟨by grind, ?_, L, E, ?_, ?_, ?_, ?_, ?_, hok, hperm, hsort, ?_, ?_, ?_,
      ?_⟩
    · show Robust (c₆.nreg ALLOC) c₆.nmem fun m => ModelDescAt m (c₆.nreg 210001) P.sheared
        P.sheared.interiorModel
      grind [Robust, ModelDescAt]
    · show c₆.nreg 210003 = L.length; omega
    · show c₆.nreg 210002 + 3 * L.length ≤ c₆.nreg ALLOC
      grind
    · show Robust (c₆.nreg ALLOC) c₆.nmem fun m => ChordListAt m (c₆.nreg 210002) L
      rw [show c₆.nreg 210002 = A + 6 by
          grind]
      intro m' hm' i hi
      obtain ⟨a1, a2, a3⟩ := fCL i hi
      have hq : ∀ q, q < 3 → m' (A + 6 + 3 * i + q) = c₃.nmem (A + 6 + 3 * i + q) := fun q hq => by
        rwd [hm', hlow₅]
      refine_script
      · grind
      · rw [auto hq 1]; omega
      · rw [auto hq 2]; omega
    · show c₆.nreg 210004 + 2 * L.length ≤ c₆.nreg ALLOC
      omega
    · show Robust (c₆.nreg ALLOC) c₆.nmem fun m => seg m (c₆.nreg 210004) (2 * L.length) = E
      rw [w4]
      intro m' hm'
      rw [← hE2]
      apply List.map_congr_left
      grind
    · show NFWithin c₆.nmem (c₆.nreg 210005) (c₆.nreg ALLOC) _
      grind
    · rw [F_buildNF]; omega
    · rw [F_buildNF]; omega
    · exact auto hcnt P.n L.length K₀ (auto Nat.le_pow_clog)
  · -- the frame
    have G₁ : Frame DrvR.drvBands c c₁ k₁ := auto frame_drv F₁ fun r hr => by
        unfold B19 at hr; simp only [decide_eq_true_eq] at hr
        rw [band_of_range (lo := 19) (by omega) (by omega), mem_drvBands]; omega
    have G₂ : Frame DrvR.drvBands c₁ c₂ k₂ := auto frame_drv F₂ fun r hr => by
        unfold Bc0 Brute.Bm B19 WalkKey.Bk at hr
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
        rw [mem_drvBands]; unfold bandOf; omega
    have G₄ : Frame DrvR.drvBands c₃ c₄ k₄ := auto frame_drv F₄ fun r hr => by
        unfold BsetB at hr; simp only [decide_eq_true_eq] at hr
        rw [band_of_range (lo := 4) (by omega) (by omega), mem_drvBands]; omega
    have G₆ : Frame DrvR.drvBands c₅ c₆ k₆ := auto frame_drv F₆ fun r hr => by
        rw [band_of_range (lo := 21) (by grind) (by grind), mem_drvBands]; omega
    have := G₁.trans (G₂.trans ((show Frame DrvR.drvBands c₂ c₃ k₃ by
        refine ⟨fun r hr hra => fg r ?_ hra, by grind, by grind, by grind, fo, by grind⟩
        by_contra hc
        push Not at hc
        exact hr (by rw [band_of_range (lo := 19) (by omega) (by omega), mem_drvBands]; omega)).trans (G₄.trans ((F₅.mono (by
          intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rw [mem_drvBands]
          rcases hb with rfl | rfl | rfl | rfl <;> simp [bBuild, bSort, bSign, bTrans]) le_rfl).trans G₆))))
    grind

/-- **The transition contract** for the count function of the driver. -/
theorem transSpec (hA : 1 ≤ A) (B : ℕ) :
    DrvR.TransSpec X (DownMath.cnt A B) :=
  transSpec_of (transCnt_cnt hA B)
