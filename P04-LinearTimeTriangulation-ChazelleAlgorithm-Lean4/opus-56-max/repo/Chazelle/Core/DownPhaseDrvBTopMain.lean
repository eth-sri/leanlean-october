module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBTopMath

/-!
# Down-phase base (D9), top level, part 3: `DrvR.BaseSpec`

**`baseSpec_of`**: from the contract of the region loop (`RegLoopSpec`), `DropAugSpec` and
`BuildNFSortedSpec`, the program `topS sR sD sB` meets the base-case contract
`DrvR.BaseSpec X cnt n₀` (for every up-phase context `X`, count function `cnt` and threshold
`n₀`).  **`baseSpec_of_regLoop`**: the instance with `dropAug` and `buildNFSorted`.

From `Inv(λ)` with `λ < 16` or `n < n₀` (so `λ < Λ = max 16 (n₀ + 1)`): reserve `10 n` words, run
the region loop with `S₀ = 5 γ + 8`, `Cm = γ + 2` (`γ = 2^(⌈βλ⌉+12)`, `reg_sizes`), splice the
new chords `L₂ = newLB` into `(L, E)` (`DrvR.splice_meets`), drop the chords that are not vertex
chords (`dropAug`) and build the normal form of the rest (`buildNFSorted`).  Its family is
`famL (L ++ L₂) ∩ Full = Full` (`newLB_facts`).  Cost: `K ≤ cnt λ (2^p + 1) ≤ Cc (2 n + 3)` with
`Cc = Σ_{λ < Λ} cnt λ`, and the region loop costs a constant per region (`top_cost`).
-/

namespace Chazelle.Core.DrvB

open Machine BuildRam
open SortL (seg)
open Chazelle.Visibility (chords)
open BTop

@[expose] public section

variable {X : MemCtx} {cnt : ℕ → ℕ} {n₀ : ℕ}

set_option maxHeartbeats 64000000 in
/-- **The top level of the base case meets `DrvR.BaseSpec`.** -/
theorem baseSpec_of (hRL : RegLoopSpec)
    (hDA : DropAugSpec) (hBS : BuildNFSortedSpec) : DrvR.BaseSpec X cnt n₀ := by
  obtain ⟨sR, κR, hsR⟩ := hRL
  obtain ⟨sD, κD, hsD⟩ := hDA
  obtain ⟨sB, κB, hsB⟩ := hBS
  obtain ⟨Λ, hΛ⟩ : ∃ x, x = max 16 (n₀ + 1) := by grind
  obtain ⟨Γ, hΓ⟩ : ∃ x, x = 2 ^ (Λ + 12) := by grind
  obtain ⟨Cc, hCc⟩ : ∃ x, x = ∑ i ∈ Finset.range Λ, cnt i := by grind
  obtain ⟨κT, hκT⟩ : ∃ x, x = topK κR (DrvR.κSpl κB) κD κB Cc Γ := by grind
  refine ⟨topS sR sD sB, κT, ?_⟩
  intro P W c hw hpre hroom
  replace hroom : c.nreg ALLOC + κT * (P.n + 1) ≤ W := hroom
  obtain ⟨hE, lam, hlamp, hlam, hInv⟩ := hpre
  obtain ⟨hG, -, hWh, -, -, -⟩ := hE
  obtain ⟨hD6, hDa, L, E, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hNW, hdeg, hwt, hcnt⟩ := hInv
  simp_rd_3
  -- the polygon
  have_hQ
  have_hn
  have hn3 : 3 ≤ P.n := by have := hQ.1; omega
  have hWn : 256 * P.n + 16 ≤ W := hWh
  have hGM : P.sheared.interiorModel.GoodModel := auto Or.inr
  -- the level and the constants
  have hlΛ : lam < Λ := by have := topGrade_le' P.n; omega
  have hγΓ : 2 ^ (Cost.ceilBeta lam + 12) ≤ Γ := by
    rw [hΓ]; exact auto Nat.pow_le_pow_right _ (by have := Cost.ceilBeta_le lam; omega)
  have hKc : L.length ≤ Cc * (2 * P.n + 3) := by
    have h3 : 2 ^ topGrade P.n ≤ 2 * P.n := auto Setup.pow_topGrade_le
    exact (count_le hcnt).trans (auto Nat.mul_le_mul (by rw [hCc]; exact cnt_le_sum cnt hlΛ))
  have hκTge : 20 * Γ + 73 ≤ κT := by rw [hκT]; exact auto topK_ge
  have hκTn : κT ≤ κT * (P.n + 1) := by grind
  -- the facts of the level
  have hMD0 := hDa.holds
  obtain ⟨hS, hC0, hCm⟩ := reg_sizes (γ := 2 ^ (Cost.ceilBeta lam + 12)) hG hok hperm hsort hdeg
    hwt (liBit_iff hMD0)
  obtain ⟨hok', hfull⟩ := newLB_facts hG hok hperm hsort (liBit_iff hMD0)
  have hAle := DrvD.arcs_length_le (M := P.sheared.interiorModel) (Q := P.sheared) (L := L) (by rw [hperm.length_eq, List.length_range])
  have hH7 : c.nreg 210005 + 7 < c.nreg ALLOC := (Gran.nf_areas hNW).1
  generalize hγ : 2 ^ (Cost.ceilBeta lam + 12) = γ at hS hC0 hCm hγΓ
  -- 1. `B₂ := ALLOC`
  obtain ⟨c₁, k₁, e₁, hk₁, a19, a01, a02, a03, f₁⟩ := auto tPre_exec (P := P) c
  have A₁ : c₁.nreg ALLOC = c.nreg ALLOC := auto f₁.1
  have m₁ : c₁.nmem = c.nmem := f₁.2.2.1
  -- 2. the reservation
  have T₁ := auto top_cost (n := P.n) (K := L.length) (K₂ := 0) (A := 0) (K' := 0) (S₀ := 5 * γ + 8)
    (Cm := γ + 2) (Mb := 0) (Cc := Cc) (Γ := Γ) (κR := κR) (κS := DrvR.κSpl κB) (κD := κD)
    (κB := κB)
  rw [← hκT] at T₁
  obtain ⟨c₂, k₂, e₂, hk₂, A₂, f₂, RF₂⟩ := auto tRes_exec (P := P) e₁.wb_right a03 a02 a01
    _ (c.nreg ALLOC)
  rw [A₁] at A₂
  have K2 : agreesOn r c₂ c, 210000 ≤ r → r < 210030 := fun r h1 h2 => by
    rw [f₂.1 r (auto bres_false), f₁.1 r (auto bpre_false)]
  have B19 : c₂.nreg 212019 = c.nreg ALLOC := by
    grind
  -- 3. the region loop
  obtain ⟨c₃, k₃, e₃, hk₃, post₃, RF₃⟩ := auto hsR P W c₂ L E (5 * γ + 8) (γ + 2) e₂.wb_right (by
      refine ⟨hG, hWh, by grind, hok, hperm, hsort, hdeg,
        ?_, by
          grind, ?_, ?_, ?_, hC0, hCm⟩
      all_goals grind)
  obtain ⟨pk, pkB, pcnt, plen, plist, pbkle, pmono, pbcnt, pmx⟩ := post₃
  rw [show liBit c₂.nmem (c₂.nreg 210001) = liBit c.nmem (c.nreg 210001) by
      grind] at pcnt plen plist pbkle pmono pbcnt
  rw [B19] at plist pbkle pmono pbcnt RF₃
  generalize hL₂ : newLB (liBit c.nmem (c.nreg 210001)) P.sheared L E = L₂
    at pcnt plen plist pbkle pmono pbcnt hok' hfull
  have hlow3 : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem := fun a ha => by
    rw [RF₃.2.2.1 a ha, show c₂.nmem = c.nmem by grind]
  have A₃ : c₂.nreg ALLOC ≤ c₃.nreg ALLOC := RF₃.2.2.2.2.2.1
  have A₃' : c₃.nreg ALLOC ≤ c₂.nreg ALLOC + k₃ := RF₃.2.2.2.2.2.2
  have K3 : agreesOn r c₃ c, 210000 ≤ r → r < 210030 := fun r h1 h2 => by
    grind
  have hW3 : c₃.nreg ALLOC ≤ W := e₃.wb_right.1 ALLOC
  -- 4. the arguments of the splice
  obtain ⟨c₄, k₄, e₄, hk₄, s20, s21, s22, s23, s24, f₄⟩ := auto tArgs_exec (P := P) c₃ e₃.wb_right
    (B₂ := c.nreg ALLOC) (H := c.nreg 210005) (MX := c₃.nreg 212018) (K₂ := L₂.length)
    _ (auto K3) rfl
  have m₄ : c₄.nmem = c₃.nmem := f₄.2.2.1
  have A₄ : c₄.nreg ALLOC = c₃.nreg ALLOC := auto f₄.1
  have K4 : agreesOn r c₄ c, 210000 ≤ r → r < 210020 := fun r h1 h2 => by
    rw [f₄.1 r (auto bargs_false), auto K3 r]
  have hlow4 : sameBelow (c.nreg ALLOC) c₄.nmem c.nmem := fun a ha => by
    rw [m₄, hlow3 a ha]
  have s23' : c₄.nreg 210023 =
      (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arcs.length := by
    rw [s23, auto hlow3 (c.nreg 210005 + 1)]; exact hNW.holds.2.1
  have hMD₄ : ModelDescAt c₄.nmem (c.nreg 210001) P.sheared P.sheared.interiorModel :=
    hDa c₄.nmem hlow4
  -- 5. the splice
  have T₂ := auto top_cost (n := P.n) (K := L.length) (K₂ := L₂.length)
    (A := (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arcs.length) (K' := 0)
    (S₀ := 5 * γ + 8) (Cm := γ + 2) (Mb := 4 * c₃.nreg 212018) (Cc := Cc) (Γ := Γ) (κR := κR)
    (κS := DrvR.κSpl κB) (κD := κD) (κB := κB)
  rw [← hκT] at T₂
  have hspl : DrvR.splCost κB c₄ = DrvR.κSpl κB * (L.length + L₂.length +
      (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arcs.length + 1) *
      (Nat.clog 2 (4 * c₃.nreg 212018) + 1) := by
    unfold DrvR.splCost
    simp_rd_2
    rw [auto K4 210003, hK, s21, s23', s24]
  obtain ⟨c₅, k₅, e₅, hk₅, ⟨keepS, postS⟩, F₅⟩ := auto DrvR.splice_meets hsB P W c₄ e₄.wb_right
    ⟨hG, hWh, by
      show ModelDescWF P (c₄.nreg ALLOC) c₄.nmem (c₄.nreg 210001)
      rw [auto K4 210001]; exact auto descWF_int,
      P.sheared.interiorModel, L, L₂, E, by
      show ModelDescAt c₄.nmem (c₄.nreg 210001) P.sheared P.sheared.interiorModel
      rw [auto K4 210001]; omega, hGM, by
      show c₄.nreg 210003 = _; rw [auto K4 210003]; omega, by
      show c₄.nreg 210002 + 3 * L.length ≤ c₄.nreg ALLOC
      rw [auto K4 210002]; omega, by
      show ChordListAt c₄.nmem (c₄.nreg 210002) L
      rw [auto K4 210002]; exact hLa c₄.nmem hlow4, by
      show c₄.nreg 210021 = _; omega, by
      show c₄.nreg 210020 + 3 * L₂.length ≤ c₄.nreg ALLOC
      omega, by
      show ChordListAt c₄.nmem (c₄.nreg 210020) L₂
      grind, hok', by
      show c₄.nreg 210004 + 2 * L.length ≤ c₄.nreg ALLOC
      rw [auto K4 210004]; omega, by
      show seg c₄.nmem (c₄.nreg 210004) (2 * L.length) = E
      rw [auto K4 210004]; exact hEa c₄.nmem hlow4, hperm, hsort, by
      show c₄.nreg 210022 + 2 * L₂.length ≤ c₄.nreg ALLOC
      omega, fun q hq => by
      show c₄.nmem (c₄.nreg 210022 + q) ≤ c₄.nreg 210023
      rw [s22, s23', m₄]; exact pbkle q hq, fun q q' hq hq' hb => by
      refine pmono q q' hq hq' ?_
      have e1 : DrvR.bkOf c₄ q = c₃.nmem (c.nreg ALLOC + 6 * P.n + q) := by
        show c₄.nmem (c₄.nreg 210022 + q) = _; rw [s22, m₄]
      have e2 : DrvR.bkOf c₄ q' = c₃.nmem (c.nreg ALLOC + 6 * P.n + q') := by
        show c₄.nmem (c₄.nreg 210022 + q') = _; rw [s22, m₄]
      omega, fun b => by
      show DrvR.bcnt (DrvR.bkOf c₄) (2 * L₂.length) b ≤ c₄.nreg 210024
      rw [s24]
      rw [show DrvR.bkOf c₄ = fun q => c₃.nmem (c.nreg ALLOC + 6 * P.n + q) by
          funext q; show c₄.nmem (c₄.nreg 210022 + q) = _; rw [s22, m₄]]; exact pbcnt b⟩
  obtain ⟨p3, p2l, p2b, p2, p4l, p4b, pperm, psort, p5l, pNW⟩ := postS P.sheared.interiorModel L L₂
    (by show ModelDescAt c₄.nmem (c₄.nreg 210001) P.sheared P.sheared.interiorModel
        rw [auto K4 210001]; omega)
    (by show c₄.nreg 210003 = _; rw [auto K4 210003]; omega)
    (by show ChordListAt c₄.nmem (c₄.nreg 210002) L
        rw [auto K4 210002]; exact hLa c₄.nmem hlow4)
    (by show c₄.nreg 210021 = _; omega)
    (by show ChordListAt c₄.nmem (c₄.nreg 210020) L₂; rw [s20, m₄]; omega)
  simp_rd
  have hk₅' : k₅ ≤ DrvR.κSpl κB * (L.length + L₂.length +
      (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arcs.length + 1) *
      (Nat.clog 2 (4 * c₃.nreg 212018) + 1) := by rw [← hspl]; omega
  have A₅ : c₄.nreg ALLOC ≤ c₅.nreg ALLOC := F₅.2.2.2.2.2.1
  have A₅' : c₅.nreg ALLOC ≤ c₄.nreg ALLOC + k₅ := F₅.2.2.2.2.2.2
  have hlow5 : sameBelow (c.nreg ALLOC) c₅.nmem c.nmem := fun a ha => by
    rw [auto F₅.2.2.1 a, hlow4 a ha]
  have r51 : c₅.nreg 210001 = c.nreg 210001 := by
    rw [auto keepS 210001, auto K4 210001]
  have hLL : (L ++ L₂).length = L.length + L₂.length := List.length_append
  -- 6. the arguments of `dropAug`
  obtain ⟨c₆, k₆, e₆, hk₆, d00, d01, d02, d03, f₆⟩ := tDrop_exec (P := P) c₅ e₅.wb_right
  have m₆ : c₆.nmem = c₅.nmem := f₆.2.2.1
  have A₆ : c₆.nreg ALLOC = c₅.nreg ALLOC := auto f₆.1
  -- 7. `dropAug`
  obtain ⟨c₇, k₇, e₇, hk₇, postD, F₇⟩ := hsD P W c₆ e₆.wb_right
    ⟨hG, hWh, by
      show c₆.nreg 200000 + 2 ≤ c₆.nreg ALLOC
      omega, by
      show c₆.nmem (c₆.nreg 200000 + 1) = 1 ↔ P.sheared.LeftInside
      rw [d00, r51, m₆, auto hlow5 (c.nreg 210001 + 1)]; exact (desc_int hMD0).2,
      L ++ L₂, by
      show c₆.nreg 200002 = _; omega, by
      show c₆.nreg 200001 + 3 * (L ++ L₂).length ≤ c₆.nreg ALLOC
      omega, by
      show ChordListAt c₆.nmem (c₆.nreg 200001) (L ++ L₂)
      rw [d01, m₆]; omega, hok', by
      show c₆.nreg 200003 + 2 * (L ++ L₂).length ≤ c₆.nreg ALLOC
      omega, by
      show (seg c₆.nmem (c₆.nreg 200003) (2 * (L ++ L₂).length)).Perm
        (List.range (2 * (L ++ L₂).length))
      rw [d03, m₆, hLL]; omega, by
      show (seg c₆.nmem (c₆.nreg 200003) (2 * (L ++ L₂).length)).Pairwise
        (P.sheared.interiorModel.codeLe P.sheared (L ++ L₂))
      rw [d03, m₆, hLL]; omega⟩
    (by show c₆.nreg ALLOC + κD * (c₆.nreg 200002 + 1) ≤ W
        rw [d02, p3, A₆]; omega)
  obtain ⟨d4l, d4b, dCL, d5, d6l, d6b, dseg, dfam, dok, dperm, dsort⟩ := postD (L ++ L₂)
    (by show c₆.nreg 200002 = _; omega)
    (by show ChordListAt c₆.nmem (c₆.nreg 200001) (L ++ L₂); rw [d01, m₆]; omega)
  simp only [rd, bandReg, bDown, Nat.reduceMul, Nat.reduceAdd] at d4l d4b dCL d5 d6l d6b dseg
  simp only [rd, bandReg, bDown, Nat.reduceMul, Nat.reduceAdd] at dfam dok dperm dsort
  have hKLlen : (DownBase.keepL (liBit c₆.nmem (c₆.nreg 200000)) P.sheared.n (L ++ L₂)).length ≤
      L.length + L₂.length := by
    rw [← hLL]; unfold DownBase.keepL; exact List.length_filter_le _ _
  have hk₇' : k₇ ≤ κD * (L.length + L₂.length + 1) := by
    have h := hk₇
    simp only [rd, bandReg, bDown, Nat.reduceMul, Nat.reduceAdd] at h
    rw [d02, p3] at h; omega
  generalize hKL : DownBase.keepL (liBit c₆.nmem (c₆.nreg 200000)) P.sheared.n (L ++ L₂) = KL
    at d4b dCL d5 d6b dseg dfam dok dperm dsort hKLlen
  generalize hDE : DownBase.dropE (liBit c₆.nmem (c₆.nreg 200000)) P.sheared.n (L ++ L₂)
    (seg c₆.nmem (c₆.nreg 200003) (2 * (L ++ L₂).length)) = DE
    at dseg dperm dsort
  have A₇ : c₆.nreg ALLOC ≤ c₇.nreg ALLOC := F₇.2.2.2.2.2.1
  have A₇' : c₇.nreg ALLOC ≤ c₆.nreg ALLOC + k₇ := F₇.2.2.2.2.2.2
  have hlow7 : sameBelow (c.nreg ALLOC) c₇.nmem c.nmem := fun a ha => by
    rw [auto F₇.2.2.1 a, m₆, hlow5 a ha]
  have r71 : c₇.nreg 210001 = c.nreg 210001 := by
    rw [auto F₇.1 _ _ (by unfold ALLOC; norm_num), f₆.1 _ (by decide), r51]
  -- 8. the arguments of `buildNFSorted`
  obtain ⟨c₈, k₈, e₈, hk₈, b00, b01, b02, b04, f₈⟩ := tBld_exec (P := P) c₇ e₇.wb_right
  have m₈ : c₈.nmem = c₇.nmem := f₈.2.2.1
  have A₈ : c₈.nreg ALLOC = c₇.nreg ALLOC := auto f₈.1
  have hMD₈ : ModelDescAt c₈.nmem (c.nreg 210001) P.sheared P.sheared.interiorModel :=
    hDa c₈.nmem fun a ha => by
      rw [m₈, hlow7 a ha]
  -- 9. `buildNFSorted`
  have T₃ := auto top_cost (n := P.n) (K := L.length) (K₂ := L₂.length)
    (A := (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arcs.length) (K' := KL.length)
    (S₀ := 5 * γ + 8) (Cm := γ + 2) (Mb := 4 * c₃.nreg 212018) (Cc := Cc) (Γ := Γ) (κR := κR)
    (κS := DrvR.κSpl κB) (κD := κD) (κB := κB)
  rw [← hκT] at T₃
  obtain ⟨c₉, k₉, e₉, hk₉, postB, F₉⟩ := hsB P W c₈ e₈.wb_right
    ⟨hG, hWh, by
      show ModelDescWF P (c₈.nreg ALLOC) c₈.nmem (c₈.nreg 40000)
      rw [b00, r71]; exact auto descWF_int,
      P.sheared.interiorModel, KL, DE, by
      show ModelDescAt c₈.nmem (c₈.nreg 40000) P.sheared P.sheared.interiorModel
      rw [b00, r71]; omega, hGM, by
      show c₈.nreg 40002 = _; omega, by
      show c₈.nreg 40001 + 3 * KL.length ≤ c₈.nreg ALLOC
      omega, by
      show ChordListAt c₈.nmem (c₈.nreg 40001) KL
      rw [b01, m₈]; omega, dok, by
      show c₈.nreg 40004 + 2 * KL.length ≤ c₈.nreg ALLOC
      omega, by
      show seg c₈.nmem (c₈.nreg 40004) (2 * KL.length) = DE
      rw [b04, m₈]; omega, dperm, dsort⟩
    (by show c₈.nreg ALLOC + κB * (c₈.nreg 40002 + 1) ≤ W
        rw [b02, d5, A₈]; omega)
  obtain ⟨b3l, bNW, bNF, -, -⟩ := postB P.sheared.interiorModel KL
    (by show ModelDescAt c₈.nmem (c₈.nreg 40000) P.sheared P.sheared.interiorModel
        rw [b00, r71]; omega)
    (by show c₈.nreg 40002 = _; omega)
    (by show ChordListAt c₈.nmem (c₈.nreg 40001) KL; rw [b01, m₈]; omega)
  have hk₉' : k₉ ≤ κB * (KL.length + 1) := by
    have h := hk₉
    simp only [rd, bandReg, bBuild, Nat.reduceMul, Nat.reduceAdd] at h
    rw [b02, d5] at h; omega
  -- 10. the output
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, o06, f₁₀⟩ := tOut_exec (P := P) c₉ e₉.wb_right
  have RF₁ : Restore.RF DrvR.drvBands (c.nreg ALLOC) c c₁ k₁ := DrvD.rf_of_frameB inDrv_pre f₁
  have RF₄ : Restore.RF DrvR.drvBands (c.nreg ALLOC) c₃ c₄ k₄ := DrvD.rf_of_frameB inDrv_args f₄
  have RF₆ : Restore.RF DrvR.drvBands (c.nreg ALLOC) c₅ c₆ k₆ := DrvD.rf_of_frameB inDrv_drop f₆
  have RF₈ : Restore.RF DrvR.drvBands (c.nreg ALLOC) c₇ c₈ k₈ := DrvD.rf_of_frameB inDrv_bld f₈
  have RF₁₀ : Restore.RF DrvR.drvBands (c.nreg ALLOC) c₉ c₁₀ k₁₀ :=
    DrvD.rf_of_frameB (DrvD.inDrv_eq (q := 210006) (by norm_num) (by norm_num)
      (by unfold ALLOC; norm_num)) f₁₀
  refine ⟨c₁₀, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (k₆ + (k₇ + (k₈ + (k₉ + k₁₀)))))))),
    Exec.seq e₁ (Exec.seq e₂ (Exec.seq e₃ (Exec.seq e₄ (Exec.seq e₅ (Exec.seq e₆ (Exec.seq e₇
      (Exec.seq e₈ (Exec.seq e₉ e₁₀)))))))), ?_, ?_, RF₁.trans (RF₂.trans (RF₃.trans (RF₄.trans (((Restore.RF.of_frame F₅ (by omega)).mono DrvD.splBands_sub le_rfl).trans (RF₆.trans (((Restore.RF.of_frame F₇ (by omega)).mono (by decide) le_rfl).trans
      (RF₈.trans (((Restore.RF.of_frame F₉ (by omega)).mono (by decide) le_rfl).trans RF₁₀))))))))⟩
  · show _ ≤ κT * (P.n + 1)
    omega
  · refine ⟨_, ?_, bNF, ?_⟩
    · show Robust (c₁₀.nreg ALLOC) c₁₀.nmem fun m => NFAt m (c₁₀.nreg 210006) _
      rw [f₁₀.1 _ (by decide), f₁₀.2.2.1, o06]; exact bNW
    · rw [F_build]
      exact dfam.trans (Set.inter_eq_right.2 hfull)

/-- **The base case from the region loop** (with `dropAug` and `buildNFSorted`). -/
theorem baseSpec_of_regLoop (hRL : RegLoopSpec) :
    DrvR.BaseSpec X cnt n₀ :=
  baseSpec_of hRL DownBase.dropAug buildNFSorted
