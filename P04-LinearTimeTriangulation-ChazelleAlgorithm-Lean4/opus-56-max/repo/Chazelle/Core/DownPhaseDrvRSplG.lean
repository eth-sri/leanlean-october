module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRSplH

/-!
# Down-phase driver (RAM side): the splice meets its specification

**`splice_meets`** (`DownPhaseDrvRSplF` for the statement): stages A (`splA_exec`), B1
(`splB1_exec`), B2 (`splB2_exec`) and the tail (`splT_exec`).
-/

namespace Chazelle.Core.DrvR

open Machine SortL BuildRam

@[expose] public section

variable {r κB : ℕ}

/-- The registers of `bDownDrv` the splice keeps. -/
theorem spl_keep
    (hr : 210000 ≤ r ∧ r < 210002 ∨ 210006 ≤ r ∧ r < 210025 ∨ 210074 ≤ r ∧ r < 220000) :
    bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) ∧ Bs56 r = false ∧ Bcp r = false ∧
      (r < 210002 ∨ 210005 < r) ∧ r ≠ 210068 ∧ r ≠ 210069 ∧ r ≠ ALLOC ∧
      (r < 210034 ∨ 210059 < r) ∧ (r < 210031 ∨ 210033 < r) ∧ BsA r = false ∧
      210000 ≤ r ∧ r < 220000 := by
  refine ⟨by grind, ?_, ?_, by omega, by omega, by omega,
    by grind, by omega, by omega, ?_, by grind⟩
  all_goals grind

/-- The registers outside the bands of the splice. -/
theorem spl_out (hr : bandOf r ∉ ({bDownDrv, bBuild, bSort, bSign} : Finset ℕ)) :
    bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) ∧ (r ≠ ALLOC → Bs56 r = false) ∧
      Bcp r = false ∧ (r < 210002 ∨ 210005 < r) ∧ r ≠ 210068 ∧ r ≠ 210069 ∧
      (r < 210034 ∨ 210059 < r) ∧ (r < 210031 ∨ 210033 < r) ∧ (r ≠ ALLOC → BsA r = false) := by
  grind

section exec

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "rw_fk" : tactic => `(tactic| (
    rw [fk _ (by norm_num) (by norm_num) (by norm_num), dk _ (by norm_num) (by norm_num) (by norm_num),
      g₁ _ (by decide)]))

set_option maxHeartbeats 4000000 in
/-- **The splice.** -/
theorem splice_meets {sB : Stmt} (hB : SortedMeets sB κB) :
    Meets (splS sB) {bDownDrv, bBuild, bSort, bSign} SplPre SplPost (fun _ c => splCost κB c) := by
  intro P W c hw hpre hroom
  obtain ⟨hG, hWn, hwf, M, L, L₂, E, hM, hgood, hK, hB0, hCL, hK₂, hB₂, hCL₂, hok, hSEb, hSE,
    hperm, hsort, hBBb, hbk, hmono, hMb⟩ := hpre
  simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hK hB0 hCL hK₂ hB₂ hCL₂ hSEb hSE hBBb hbk hmono hMb hM hwf
  set K := L.length with hKd
  set K₂ := L₂.length with hK₂d
  set A := c.nreg 210023 with hAd
  set Mb := c.nreg 210024 with hMbd
  set A₀ := c.nreg ALLOC with hA₀
  set BB := c.nreg 210022 with hBBd
  set bk : ℕ → ℕ := fun q => c.nmem (BB + q) with hbkd
  have hcost : splCost κB c = κSpl κB * (K + K₂ + A + 1) * (Nat.clog 2 Mb + 1) := by
    unfold splCost; simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd]; grind
  have hroom' : A₀ + κSpl κB * (K + K₂ + A + 1) * (Nat.clog 2 Mb + 1) ≤ W := by
    grind
  have hcl : 1 ≤ Nat.clog 2 Mb + 1 := by omega
  have hbase : K + K₂ + A + 1 ≤ (K + K₂ + A + 1) * (Nat.clog 2 Mb + 1) :=
    by grind
  have hB2c := splB2Cost_le (bk := bk) (hbk)
    (hMb)
  have hκ : κSpl κB * (K + K₂ + A + 1) * (Nat.clog 2 Mb + 1) =
      120000 * ((K + K₂ + A + 1) * (Nat.clog 2 Mb + 1)) +
        κB * ((K + K₂ + A + 1) * (Nat.clog 2 Mb + 1)) := by grind
  have hB2c' : 11200 * (2 * K₂ + A + 1) * (Nat.clog 2 Mb + 1) ≤
      22400 * ((K + K₂ + A + 1) * (Nat.clog 2 Mb + 1)) := by
    grind
  have hκB : κB * (K + K₂ + 1) ≤ κB * ((K + K₂ + A + 1) * (Nat.clog 2 Mb + 1)) :=
    by grind
  rw [hκ] at hroom'
  -- stage A: the new chord list
  obtain ⟨c₁, k₁, e₁, hk₁, w₁, a25, a26, a27, a28, a29, a34, aA, aCL, alow, af, arr⟩ :=
    auto splA_exec (P := P) c hw rfl hK rfl hK₂ rfl rfl
  have g₁ := af.1
  have b21 : ∀ r, 210000 ≤ r → r < 220000 → bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) := by
    grind
  set L' := L ++ L₂ with hL'
  have hlen : L'.length = K + K₂ := by rw [hL', List.length_append]
  -- stage B1: the records
  obtain ⟨c₂, k₂, e₂, hk₂, w₂, d40, d42, d421, d31, d32, d33, dA, drec, dlow, -, dfr, drr, drm, dout⟩ :=
    auto splB1_exec hWn c₁ w₁
      (A := A) (by rwd [g₁]) a26 a25 a27 a28
      (by rwd [g₁])
  rw [aA] at d42 dA drec dlow drm
  -- registers of band `bDownDrv` kept by stage B1
  have dk : agreesOn r c₂ c₁, 210000 ≤ r → r < 220000 → (r < 210031 ∨ 210033 < r) :=
    fun r h1 h2 h3 => dfr r (b21 r h1 h2) h3 (by unfold ALLOC; omega)
  -- memory below `A₀`
  have hlow2 : sameBelow A₀ c₂.nmem c.nmem := fun a ha => by rwd [dlow, alow a ha]
  obtain ⟨hM₂, hwf₂⟩ := auto desc_agree
  -- stage B2: the sorted new codes
  have hroomB2 : c₂.nreg ALLOC + splB2Cost bk (2 * K₂) A + 1 ≤ W := by omega
  obtain ⟨c₃, k₃, e₃, hk₃, w₃, f48, fperm, fsort, fRb, fA, flow, f40, f42, f421, f34, ffr, frr, frm,
    fout⟩ := auto splB2_exec hG hWn c₂ w₂ (T := A₀ + 3 * (K + K₂)) (bk := bk)
      (by rw [dk _ (by norm_num) (by norm_num) (by norm_num), g₁ _ (by decide)]) d31 d32 d33 d40
      d42 _ (auto hwf₂.mono) hM₂ hok drec
      _ _ _
      (fun q hq => by rwd [hlow2]) (hbk)
      (hmono)
  rw [dA] at f48 fA flow frm
  -- registers of band `bDownDrv` kept by stage B2
  have fk : agreesOn r c₃ c₂, 210000 ≤ r → r < 220000 → (r < 210034 ∨ 210059 < r) :=
    fun r h1 h2 h3 => ffr r (b21 r h1 h2) h3 (by unfold ALLOC; omega)
  have hlow3 : sameBelow (A₀ + 3 * (K + K₂) + 10 * (K + K₂)) c₃.nmem c₂.nmem := flow
  have hA₃lo : A₀ + 13 * (K + K₂) ≤ c₃.nreg ALLOC := by omega
  have hCC : splCCost K K₂ ≤ 22066 * (K + K₂) + 40 := by unfold splCCost; omega
  -- the registers at `c₃`
  have t01 : c₃.nreg 210001 = c.nreg 210001 := by
    rw_fk
  have t04 : c₃.nreg 210004 = c.nreg 210004 := by
    rw_fk
  have t25 : c₃.nreg 210025 = K + K₂ := by
    rw [fk _ (by norm_num) (by norm_num) (by norm_num), dk _ (by norm_num) (by norm_num) (by norm_num),
      a25]
  have t26 : c₃.nreg 210026 = A₀ := by
    rw [fk _ (by norm_num) (by norm_num) (by norm_num), dk _ (by norm_num) (by norm_num) (by norm_num),
      a26]
  have t27 : c₃.nreg 210027 = 2 * K := by
    rw [fk _ (by norm_num) (by norm_num) (by norm_num), dk _ (by norm_num) (by norm_num) (by norm_num),
      a27]
  have t28 : c₃.nreg 210028 = 2 * K₂ := by
    rw [fk _ (by norm_num) (by norm_num) (by norm_num), dk _ (by norm_num) (by norm_num) (by norm_num),
      a28]
  have t29 : c₃.nreg 210029 = 2 * (K + K₂) := by
    rw [fk _ (by norm_num) (by norm_num) (by norm_num), dk _ (by norm_num) (by norm_num) (by norm_num),
      a29]
  -- the memory at `c₃`
  have hm3 : sameBelow A₀ c₃.nmem c.nmem := fun a ha => by
    rwd [hlow3, hlow2 a ha]
  obtain ⟨hM₃, hwf₃⟩ := desc_agree hwf hM hm3
  have hCL₃ : ChordListAt c₃.nmem A₀ (L ++ L₂) := fun i hi => by
    obtain ⟨x1, x2, x3⟩ := aCL i hi
    rw [hlen] at hi
    exact ⟨by rw [auto hlow3, auto dlow]; omega,
      by rw [auto hlow3, auto dlow]; omega,
      by rw [auto hlow3, auto dlow]; omega⟩
  have hrec₃ : RecsAt c₃.nmem (A₀ + 3 * (K + K₂)) L' := fun q hq => by
    obtain ⟨r1, r2, r3, r4⟩ := drec q hq
    exact ⟨by rw [auto hlow3]; omega, by rw [auto hlow3]; omega,
      by rw [auto hlow3]; omega, by rw [auto hlow3]; omega⟩
  have hE₃ : seg c₃.nmem (c.nreg 210004) (2 * K) = E := by
    rw [seg_congr fun i hi => auto hm3]; omega
  -- the tail
  obtain ⟨c₄, k₄, e₄, hk₄, tAlo, tAhi, t2, t3, t4lo, t4hi, tseg, t5lo, tnf, tlow, tfr, trr, trm,
    tout⟩ := splT_exec (P := P) (W := W) hB hG hWn c₃ w₃ (D := c.nreg 210001)
      (T := A₀ + 3 * (K + K₂)) (SE := c.nreg 210004) (Rb := c₃.nreg 210048) (A₀ := A₀) (M := M)
      (L := L) (L₂ := L₂) (E := E) (E₂ := seg c₃.nmem (c₃.nreg 210048) (2 * K₂))
      t01 t25 t26 t27 t28 t29 t04 rfl f34 f40 f42 (by omega) (by omega)
      (auto hwf₃.mono) hM₃ hgood hok hCL₃ hrec₃ (by omega) hE₃ (by omega) rfl (by omega)
      hperm hsort fperm fsort (by grind)
  obtain ⟨sP, sS⟩ := auto DownDrv.splice_ok
  rw [List.length_append] at sP
  refine ⟨c₄, k₁ + (k₂ + (k₃ + k₄)), e₁ ;; e₂ ;; e₃ ;; e₄, ?_, ⟨fun r hr => ?_, ?_⟩,
    fun r hr hra => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_, ?_, by omega, by omega⟩
  · -- the cost
    show k₁ + (k₂ + (k₃ + k₄)) ≤ splCost κB c
    rw [hcost]
    unfold splTCost at hk₄
    rw [← hKd, ← hK₂d] at hk₄
    omega
  · -- the registers kept
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := spl_keep hr
    rw [auto tfr r, auto fk r, auto dk r, g₁ r x10]
  · -- the outputs
    intro M₀ L₀ L₂₀ hM₀ hK₀ hCL₀ hK₂₀ hCL₂₀
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hM₀ hK₀ hCL₀ hK₂₀ hCL₂₀ ⊢
    rw [NFLoc.modelDesc_unique hM₀ hM, BuildNF.chordListAt_unique hCL₀ hCL (by omega), BuildNF.chordListAt_unique hCL₂₀ hCL₂ (by omega), t2, t3, tseg]
    refine ⟨rfl, le_refl _, by omega, fun i hi => ?_, by omega, t4hi, sP, sS, by omega, tnf⟩
    obtain ⟨x1⟩ := hCL₃ i hi
    rw [List.length_append] at hi
    exact ⟨by rw [auto tlow]; omega, by rw [auto tlow]; omega,
      by rw [auto tlow]; omega⟩
  · -- the frame: registers
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := spl_out hr
    rw [auto tfr r x1 (x2 hra), auto ffr r, auto dfr r, g₁ r (x9 hra)]
  · -- real registers
    obtain ⟨x1, -, -, -, -, -, x7, -⟩ := spl_out hr
    rw [trr r x1, frr r x1 x7, drr r x1, arr]
  · rwd [tlow, hm3 a ha]
  · rw [auto trm a, auto frm a, auto drm a, af.2.2.1]
  · rw [tout, fout, dout, af.2.2.2]
