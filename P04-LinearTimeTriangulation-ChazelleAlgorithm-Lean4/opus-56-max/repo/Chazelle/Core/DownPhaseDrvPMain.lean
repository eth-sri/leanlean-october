module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPBuild
public import Chazelle.Core.DownPhaseDrvRPieceSpec
public import Chazelle.Core.BruteMain
public import Chazelle.Core.Granularize

/-!
# Down-phase pieces (D4): `DrvR.PieceSpec`

**`pieceSpec_of`**: from Lemma 4.1 (`Lemma41Spec O`), the procedure `pieceS` (descriptor part
`frontS`, chord list `listS`, build `buildS`, granularity enforcement `granS`; brute force,
`BuildNFSpec`, `GranularizeSpec` are the project's theorems `brute`, `buildNF`, `granularize`)
meets the contract `DrvR.PieceSpec O` of one piece of a region chain, with cost constant `κP`.
-/

namespace Chazelle.Core.DrvP

open Machine NFLoc

@[expose] public section

variable {Q P : Polygon} {H : Host} {C : Chain} {m₀ m m' : ℕ → ℕ} {A E HB g A' : ℕ}
  {O : OracleIface}

/-- **The cost constant of a piece.** -/
def κP (κL κB κBd : ℕ) (κG : ℕ → ℕ) : ℕ :=
  141204 + κLst κL κB + 1950481 * κBd + 1950481 * κG 4 + 9

/-- The arithmetic of the cost of a piece. -/
theorem piece_cost (κL κB κBd κG4 μ X K : ℕ) (hX : μ + 1 ≤ X) (hK : K ≤ 1950480 * X) :
    (1204 * μ + 140000) + κLst κL κB * X + (κBd * (K + 1) + 4) + (κG4 * (K + 1) + 5) ≤
      (141204 + κLst κL κB + 1950481 * κBd + 1950481 * κG4 + 9) * X := by
  rw [show (141204 + κLst κL κB + 1950481 * κBd + 1950481 * κG4 + 9) * X =
      141204 * X + κLst κL κB * X + κBd * (1950481 * X) + κG4 * (1950481 * X) + 9 * X by ring]
  have h1 : κBd * (K + 1) ≤ κBd * (1950481 * X) := auto Nat.mul_le_mul_left
  have h2 : κG4 * (K + 1) ≤ κG4 * (1950481 * X) := auto Nat.mul_le_mul_left
  omega

/-- The model descriptor of a piece is robust. -/
theorem desc_robust
    (hH : Robust A m₀ fun m' => HostAt m' HB H) (hlow : sameBelow A m m₀)
    (hAE : A + 6 ≤ E) (hP : C.P = H.poly Q)
    (d0 : m A = 0) (d1 : m (A + 1) = HB) (d2 : m (A + 2) = C.s) (d3 : m (A + 3) = C.m)
    (d4 : m (A + 4) = C.topIdx) (d5 : m (A + 5) = 1 ↔ C.sideBeta = true) :
    Robust E m (fun m' => m' A = 0 ∧ ChainDescAt m' (A + 1) Q H C ∧ m' (A + 1) = HB) := by
  intro m' hm'
  have e0 : m' A = m A := by grind
  refine ⟨by omega, ⟨?_, hP, ?_, ?_, ?_, ?_⟩, by grind⟩
  · rw [show m' (A + 1) = HB by grind]; exact auto hH m'
  all_goals grind

/-- The model descriptor of a piece is well formed. -/
theorem desc_wf
    (hdesc : m A = 0 ∧ ChainDescAt m (A + 1) P.sheared H C ∧ m (A + 1) = HB)
    (hAE : A + 6 ≤ E) (hHB : HB + 3 * H.length + 4 ≤ E) (hl : H.length ≤ 64)
    (hwf : HostWF P.n H) (hs : C.s < C.P.n) : ModelDescWF P E m A := by
  obtain ⟨h0, hd, h1⟩ := hdesc
  refine ⟨hAE, fun _ => ⟨by omega, fun H' C' hd' => ?_⟩⟩
  have hH' := hostAt_unique hd'.1 hd.1
  subst hH'
  have hP : C'.P = C.P := by rw [hd'.2.1, hd.2.1]
  have hs' : C'.s = C.s := by rw [← hd'.2.2.1, hd.2.2.1]
  grind

theorem modelDescAt_of
    (hdesc : m A = 0 ∧ ChainDescAt m (A + 1) Q H C ∧ m (A + 1) = HB) :
    ModelDescAt m A Q C.model :=
  auto Or.inl

theorem gradeCtx_frame
    (h : O.gradeCtx.holds P m g A) (hm : sameBelow A m' m) (hA : A ≤ A') :
    O.gradeCtx.holds P m' g A' :=
  O.gradeCtx.mono P m' g A A' hA (O.gradeCtx.local_ P m m' g A (by grind) h)

set_option maxHeartbeats 16000000 in
/-- **The pieces of a region chain (D4)**, from Lemma 4.1. -/
theorem pieceSpec_of (hL : Lemma41Spec O) : DrvR.PieceSpec O := by
  classical
  obtain ⟨sL, κL, hLm⟩ := (lemma41Spec_iff O).1 hL
  obtain ⟨sB, κB, hBm⟩ := bruteSpec_iff.1 brute
  obtain ⟨sBd, κBd, hBdm⟩ := buildNFSpec_iff.1 buildNF
  obtain ⟨sG, κG, hGm⟩ := granularizeSpec_iff.1 granularize
  refine ⟨pieceS sL sB sBd sG, κP κL κB κBd κG, fun P W c hw hpre hroom => ?_⟩
  obtain ⟨hG, hW, hgr, hD4, hm1, hkind, H, hH, hHA, hl, hwf, hreg, hsimp, hsm, hleaf, hconn⟩ :=
    hpre
  obtain ⟨A, hA⟩ : ∃ A, c.nreg ALLOC = A := by grind
  obtain_μ
  have hμX : μ + 1 ≤ lemma41Nat μ + 1 := by have := le_lemma41Nat μ; omega
  replace hroom : A + κP κL κB κBd κG * (lemma41Nat μ + 1) ≤ W := by
    rw [← hA, ← hμ]; omega
  have hn := qof_n P
  have hNpts : (H.poly P.sheared).n = (H.pts P.sheared.n).length := DownMath.host_poly_n _ _
  let CH : Chain := ⟨H.poly P.sheared, c.nreg 218001, c.nreg 218002, hm1, by omega⟩
  have hCHP : CH.P = H.poly P.sheared := rfl
  have hCHs : CH.s = c.nreg 218001 := rfl
  have hCHm : CH.m = c.nreg 218002 := rfl
  have hgh : c.nreg 218008 + 3 < A := by rw [← hA]; exact (ShootCut.grade_low hgr).1
  -- the leaf facts
  have hleaf' : ¬ c.nreg 218002 < 65 → c.nreg 218002 ≤ 2 ^ c.nreg 218005 ∧
      c.nreg 218005 ≤ c.nmem (c.nreg 218008) ∧ c.nreg 218004 + c.nreg 218002 + 1 ≤ P.sheared.n ∧
      ∀ k, k ≤ c.nreg 218002 →
        (H.pts P.sheared.n).getD (c.nreg 218001 + k) (.vtx 0) = .vtx (c.nreg 218004 + k) := by
    grind
  have hcost0 := piece_cost κL κB κBd (κG 4) μ (lemma41Nat μ + 1) 0 hμX (Nat.zero_le _)
  have hκP : κP κL κB κBd κG = 141204 + κLst κL κB + 1950481 * κBd + 1950481 * κG 4 + 9 := rfl
  rw [← hκP] at hcost0
  -- 1. the descriptor part
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, d10, d99, gin₁, gout₁, v20, v21, v22, ml₁, d0, d1, d2, d3, d4,
    d5⟩ := auto frontS_exec c hw hG hW hgr hm1 hH hHA hl hwf hsm hleaf'
      _ CH
  rw [hA] at d10 d99 ml₁ d0 d1 d2 d3 d4 d5
  rw [hμ] at hk₁
  have w₁ := e₁.wb_right
  have i₁ := gin₁
  -- 2. the chord list
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, gin₂, L, hCL, hK, hB, hok, hdeg, hwt, hKc⟩ :=
    auto listS_exec hLm hBm c₁ w₁ hG hW
      (by rwd [i₁, d99]
          exact gradeCtx_frame (by rwa [← hA]) (ml₁) (by omega))
      v21 v22 _
      _
      _
      _
      CH hsimp _
      (fun hk CQ hQ hs hm => by
        rwd [i₁] at hk hs hm
        obtain ⟨-, -, a3, -, a5⟩ := hleaf hk
        rw [hn] at a3
        refine twin_leaf hQ hs (by omega) hCHP (by grind)
          (by omega) fun k hk' => ?_
        grind [pt])
      (by rw [d99, auto i₁, hμ]
          omega)
  rwd [i₁, hμ] at hk₂ hKc
  rwd [i₁] at hwt
  have w₂ := e₂.wb_right
  -- the descriptor, robustly
  have hwf' : HostWF P.n H := by grind
  have hR₁ : Robust (c₁.nreg ALLOC) c₁.nmem (fun m => m A = 0 ∧
      ChainDescAt m (A + 1) P.sheared H CH ∧ m (A + 1) = c.nreg 218000) := by
    rw [d99]
    exact desc_robust (by rwa [← hA]) (by omega) le_rfl hCHP d0 d1 d2 d3 d4 d5
  have hs_lt : CH.s < CH.P.n := by grind
  have hA₂ : A + 6 ≤ c₂.nreg ALLOC := by grind
  have hR₂ := hR₁.frame F₂
  have r10₂ : c₂.nreg 218010 = A := by
    rwd [gin₂, d10]
  have hcost := piece_cost κL κB κBd (κG 4) μ (lemma41Nat μ + 1)
    (L.length * (Nat.clog 2 L.length + 1)) hμX hKc
  rw [← hκP] at hcost
  have hk₂A : c₂.nreg ALLOC ≤ A + 6 + k₂ := by grind
  -- 3. the build
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, gin₃, N₁, hN1, hN2, hN3, hN4⟩ := auto buildS_exec hBdm c₂ w₂ hG hW
    (by rw [r10₂]; exact auto desc_wf hR₂.holds)
    (by rw [r10₂]; exact modelDescAt_of hR₂.holds) (auto Or.inl)
  have w₃ := e₃.wb_right
  -- 4. the granularity enforcement
  have r10₃ : c₃.nreg 218010 = A := by rwd [gin₃, r10₂]
  have r07₃ : c₃.nreg 218007 = c.nreg 218007 := by
    rwd [gin₃, gin₂,
      i₁]
  have hR₃ := hR₂.frame F₃
  have hA₃ : A + 6 ≤ c₃.nreg ALLOC := hA₂.trans F₃.2.2.2.2.2.1
  have hk₃A := F₃.2.2.2.2.2.2
  have hlenN : N₁.chords.length = L.length := by grind
  have hFN : N₁.F CH.model P.sheared = CH.model.famOf P.sheared L := BoxT.F_eq_famOf hN4
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, gin₄, N₂, hM1, hM2, hcan⟩ := auto granS_exec hGm c₃ w₃ hG hW
    (by rw [r10₃]; exact auto desc_wf hR₃.holds)
    (by rw [r10₃]; exact modelDescAt_of hR₃.holds) (auto Or.inl) hN2 hN3
    _ _
    (by rw [hlenN]
        omega)
  rw [hlenN] at hk₄
  rw [r07₃] at hcan
  have hR₄ := hR₃.frame F₄
  have hA₄ : A + 6 ≤ c₄.nreg ALLOC := hA₃.trans F₄.2.2.2.2.2.1
  have r10₄ : c₄.nreg 218010 = A := by rwd [gin₄, r10₃]
  have ex : Exec P W (pieceS sL sB sBd sG) c c₄ (k₁ + (k₂ + (k₃ + k₄))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄
  have F := F₁.trans (F₂.trans (F₃.trans F₄))
  refine ⟨c₄, _, ex, ?_, ⟨fun q hq hq' => ?_, ?_, ?_, ?_, fun H' C' hH' hP' hs' hm' => ?_⟩,
    by grind⟩
  · -- the cost
    show _ ≤ κP κL κB κBd κG * (lemma41Nat (c.nreg 218005) + 1)
    rw [hμ]
    omega
  · -- the registers of the driver
    have hq21 : bandOf q = 21 := hq
    unfold bandOf at hq21
    rw [auto gin₄ q, auto gin₃ q, auto gin₂ q,
      auto gout₁ q]
  · omega
  · omega
  · rw [r10₄]; exact auto desc_wf hR₄.holds
  · -- the descriptor and the normal form of the chain
    have hHH := hostAt_unique hH' hH.holds
    subst hHH
    have hCC : C' = CH := auto chain_eq
    subst hCC
    refine ⟨by rw [r10₄]; omega, N₂, hM2, canonical_cap hcan hD4⟩
