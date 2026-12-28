module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRTailSpec
public import Chazelle.Core.DownPhaseDrvRLvC
public import Chazelle.Core.DownPhaseDrvRCostSpec
public import Chazelle.Core.DownPhaseDrvBSize
public import Chazelle.Core.DownPhaseMathRec
public import Chazelle.Core.RestoreTKey
public import Chazelle.Core.Setup

/-!
# Down-phase driver: one level from its parts (`LevelSpec`)

`levelSpec_of_loop`: the program `lvPar ; lvLoop sH sR sX ; sT` meets `DrvR.LevelSpec (gradeCtx O)
DrvR.lvCnt n₀` (`n₀` from `LvCostSpec` (a)) given the region loop's contract `LoopOK` (the
statement of `DrvR.lvLoop_exec`), the tail `LvTailSpec O` and the level cost `LvCostSpec`:

1. `lvPar_exec` (parameters, region table);
2. the context `LvCtx` at the configuration after `lvPar` (`ctx_of`): the region correspondence
   from `IsNF` of the build (`DownMath.isNF_build`), `L ≠ []` (`DrvB.n_le_of_empty` and the
   threshold), the bounds `big`, `big2` (the threshold), the `LeftInside` bit from the interior
   model descriptor;
3. the loop invariant at `j = 0` (`lvInv_zero`);
4. the loop, the tail, the frame and the cost (`lv_cost`).
-/

namespace Chazelle.Core.DrvLS

open Machine Programs
open SortL (seg)
open DrvR

@[expose] public section

variable {lam n B κH κR κX : ℕ} {P Q : Polygon}

/-- The step bound of one region (the `Kb` of `lvLoop_exec`). -/
noncomputable def lvKb (κH κR κX lam : ℕ) : ℕ :=
  30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) +
    lvNch (nextLvl lam)

attribute [grind =] lvKb

/-- **The contract of the region loop** (the statement of `DrvR.lvLoop_exec`). -/
def LoopOK (O : OracleIface) (sH sR sX : Stmt) (κH κR κX : ℕ) : Prop :=
  ∀ (P : Polygon) (W : ℕ) (c₁ c : Config) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ)
    (reg : ℕ → Set Point) (lam Kb : ℕ),
    LvCtx O P W c₁ L E reg lam →
    30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) +
      lvNch (nextLvl lam) ≤ Kb →
    c₁.nreg ALLOC + (L.length + 1) * Kb ≤ W →
    LvInv O P W c₁ L E reg Kb 0 c →
    ∃ c' k, Exec P W (lvLoop sH sR sX) c c' k ∧ LvInv O P W c₁ L E reg Kb (L.length + 1) c' ∧
      k ≤ (Kb + 2) * (L.length + 1) + 2 ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k

theorem nextLvl_ge (h : 16 ≤ lam) : 15 ≤ nextLvl lam := by
  unfold nextLvl
  have := ceilBeta_mono h
  have e : Cost.ceilBeta 16 = 4 := by rw [Setup.ceilBeta_eq]
  omega

/-- The arithmetic of the cost of one level. -/
theorem lv_cost (K X κH κR κX κc κT N Kb : ℕ) (hX : 1 ≤ X) (hN : N ≤ κc * X)
    (hKb : Kb = 30 + κH + κR * X + κX * (N + 1) + N) :
    9 * (K + 1) + 48 + (Kb + 2) * (K + 1) + κT * (K + 1) * X ≤
      (89 + κH + κR + κX + κX * κc + κc + κT) * ((K + 1) * X) := by
  have h2 : (Kb + 2) * (K + 1) ≤ (32 + κH + κR + κX + κX * κc + κc) * ((K + 1) * X) := by
    calc (Kb + 2) * (K + 1) ≤ (32 + κH + κR + κX + κX * κc + κc) * X * (K + 1) :=
          Nat.mul_le_mul_right _ (by
        rw [hKb]
        have a1 : κH ≤ κH * X := Nat.le_mul_of_pos_right _ hX
        have a2 : κX * (N + 1) ≤ κX * κc * X + κX * X := by
          have : κX * (N + 1) ≤ κX * (κc * X + X) := auto Nat.mul_le_mul_left
          grind
        grind)
      _ = _ := by ring
  have h3 : 9 * (K + 1) + 48 ≤ 57 * ((K + 1) * X) := by
    have : K + 1 ≤ (K + 1) * X := Nat.le_mul_of_pos_right _ hX
    omega
  grind

theorem rd21 (c : Config) (i : ℕ) : rd c bDownDrv i = c.nreg (210000 + i) := rfl

/-- `L ≠ []` above the threshold. -/
theorem ne_nil_of_big {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}
    (hG : P.GoodEnv) (hperm : E.Perm (List.range (2 * L.length)))
    (hwt : P.sheared.interiorModel.Semigranular
      ((BuildNF.buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared)
      (2 ^ (Cost.ceilBeta lam + 12)))
    (hlp : lam ≤ topGrade P.n)
    (hbig : 2 ^ (Cost.ceilBeta (topGrade P.n) + 13) + 200 ≤ P.n) : L ≠ [] := by
  intro hL
  subst hL
  have_hQ
  have h := DrvB.n_le_of_empty hQ (by simpa using hperm) hwt
  have_hn
  have h1 : 2 ^ (Cost.ceilBeta lam + 12) ≤ 2 ^ (Cost.ceilBeta (topGrade P.n) + 12) :=
    auto Nat.pow_le_pow_right _ (by have := ceilBeta_mono hlp; omega)
  grind

/-- The bounds `big`, `big2` of the context above the threshold. -/
theorem big_of (h16 : 16 ≤ lam) (hlp : lam ≤ topGrade n)
    (hbig : 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n) :
    3 * 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) + 129 ≤ n - 1 ∧
      2 ^ (Cost.ceilBeta (nextLvl lam) + 12) ≤ n - 1 := by
  have hμ := nextLvl_lt h16
  have hc : Cost.ceilBeta (nextLvl lam) ≤ Cost.ceilBeta (topGrade n) :=
    auto ceilBeta_mono
  have h1 : 2 ^ (Cost.ceilBeta (nextLvl lam) + 12) ≤ 2 ^ (Cost.ceilBeta (topGrade n) + 12) :=
    auto Nat.pow_le_pow_right
  grind

/-- The `LeftInside` bit of the interior model descriptor. -/
theorem li_of_desc {m : ℕ → ℕ}
    (h : ModelDescAt m B Q Q.interiorModel) : m (B + 1) = 1 ↔ Q.LeftInside := by
  rcases h with ⟨-, H, C, -, hM⟩ | ⟨-, hli, -⟩
  · exact absurd hM.symm (Restore.chainModel_ne_interior C Q)
  omega

/-- The constant of a level. -/
def κLv (κH κR κX κc κT : ℕ) : ℕ := 89 + κH + κR + κX + κX * κc + κc + κT

attribute [grind =] κLv

set_option maxHeartbeats 8000000 in
/-- **One level from its parts**, given the region loop's contract. -/
theorem levelSpec_of_loop {O : OracleIface} {sH sR sX : Stmt}
    (hloop : LoopOK O sH sR sX κH κR κX) (hT : LvTailSpec O) (hC : LvCostSpec) :
    ∃ n₀, LevelSpec O.gradeCtx lvCnt n₀ := by
  obtain ⟨⟨n₀, hn₀⟩, hb⟩ := hC
  obtain ⟨κc, hκc⟩ := hb 0
  obtain ⟨sT, κT, hTm⟩ := hT
  refine ⟨n₀, lvPar ;; lvLoop sH sR sX ;; sT, κLv κH κR κX κc κT,
    fun P W c hw hpre hroom => ?_⟩
  obtain ⟨hE, hn, h16, hlp, hInv⟩ := hpre
  beta_reduce at hroom ⊢
  obtain ⟨hG, hW3, hWh, hS, hXh, hcap⟩ := hE
  obtain ⟨lam, hlam⟩ : ∃ lam, c.nreg 210000 = lam := by grind
  simp only [rd21, Nat.reduceAdd] at h16 hlp hInv hroom
  rw [hlam] at h16 hlp hInv hroom
  obtain ⟨hD, hDa, L, E, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hN, hdeg, hwt, hcnt⟩ := hInv
  have_hQ
  obtain ⟨-, -, -, reg, g1, g2, g3, g4, -⟩ := auto DownMath.isNF_build
  set X := lemma41Nat (nextLvl lam) + 1 with hX
  set K := L.length with hKdef
  have hμ15 := nextLvl_ge h16
  set Kb := lvKb κH κR κX lam with hKb
  have hcost := auto lv_cost K X κH κR κX κc κT (lvNch (nextLvl lam)) Kb _ _ rfl
  rw [← show κLv κH κR κX κc κT = 89 + κH + κR + κX + κX * κc + κc + κT from rfl] at hcost
  have hK' : c.nreg 210003 = K := hK
  replace hroom : c.nreg ALLOC + κLv κH κR κX κc κT * ((K + 1) * X) ≤ W := by
    grind
  obtain ⟨c₁, k₁, e₁, hk₁, a00, a01, a02, a03, a04, a06, a07, b08, b08', a14, a15, a16, a17, d09,
    d11, d99, d10, d12, d13, w₁, hreg, hmm, F₁⟩ := auto lvPar_exec (P := P) c hw rfl hlam rfl hK' hS.holds
  have keep : agreesOn q c₁ c, 210000 ≤ q → q ≤ 210005 := fun q h1 h2 =>
    auto hreg q
  have k230 : agreesOn q c₁ c, 230000 ≤ q → q ≤ 230001 := fun q h1 h2 =>
    auto hreg q
  have hc1 : c₁.nreg (coreReg 1) = c.nreg (coreReg 1) := auto k230 230001
  -- 2. the context
  have ctx : LvCtx O P W c₁ L E reg lam := by
    refine ⟨hG, hW3, hWh, ?_, ?_, ?_, h16, hlp, ne_nil_of_big hG hperm hwt hlp (hn₀ _ hn), hok,
      hperm, hsort, hdeg, hwt, ⟨g1, g2, g3, g4⟩, ?_, by grind,
      a02, a04, a06, a07, b08, ?_, ?_, a14, (big_of h16 hlp (hn₀ _ hn)).1,
      (big_of h16 hlp (hn₀ _ hn)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d09, hmm, show c₁.nreg (coreReg 0) = c.nreg (coreReg 0) from auto k230 230000]; omega
    · grind
    · grind
    · rwd [d09, hmm, keep]; exact hN
    · rw [b08']; exact li_of_desc hDa.holds
    · omega
    · rwd [d09, hmm, keep]; exact hDa
    · rwd [d09, keep]; exact hD
    · grind
    · rwd [d09, keep]; exact hLb
    · rwd [d09, hmm, keep]; exact hLa
    · rwd [d09, keep]; exact hEb
    · rwd [d09, hmm, keep]; exact hEa
  -- 3. the loop invariant at the start
  have hn3 := hQ.1
  obtain ⟨c₂, k₂, e₂, I₂, hk₂, hA₂⟩ := auto hloop P W c₁ c₁ L E reg lam Kb ctx le_rfl
    _ (by
      refine ⟨w₁, d10, by omega, by omega, by omega, by grind,
        by omega, by grind, rfl, le_rfl, by simp,
        fun _ => ⟨P.sheared, 0, 1, le_rfl, by omega⟩,
        fun _ => BuildNF.buildNF P.sheared.interiorModel P.sheared L E, fun _ => 0, fun _ => [],
        by rw [d12]; simp, by omega, Or.inl d13,
        by omega⟩)
  -- 5. the tail
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, h00, hInv₃⟩ := hTm Kb P W c₁ c₂ L E reg lam ctx hcnt I₂
    (by generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom
        grind)
  obtain ⟨-, -, -, -, m₂, rm₂, r₂, rr₂, o₂, a₂, -⟩ := I₂
  have b21 := bDownDrv_mem_drvBands
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- the cost
    simp only [rd21, Nat.reduceAdd]
    rw [hlam, hK']
    generalize κLv κH κR κX κc κT * ((K + 1) * X) = u at hcost hroom ⊢
    grind
  · simp only [rd21, Nat.reduceAdd]; omega
  · simp only [rd21, Nat.reduceAdd]; grind
  · -- the frame
    refine ⟨fun r hr hrA => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [F₃.1 r hr hrA, r₂ r hr hrA, F₁.1 r (fun h => auto hr) hrA]
    · rw [F₃.2.1 r hr, rr₂ r hr, F₁.2.1 r fun h => auto hr]
    · rwd [F₃.2.2.1, m₂, hmm]
    · rwd [F₃.2.2.2.1, rm₂, F₁.2.2.2.1 a ha]
    · grind
    · grind
    · grind
