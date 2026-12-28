module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvLMFam

/-!
# Down-phase level math (D7): `levelMathSpec`

**`levelMathSpec : DrvR.LevelMathSpec`**, the math of one level:

1. the hosts (`host_facts`, weight bound `2^(⌈βλ⌉+12) = 2 · 2^μ`);
2. the size of the kept lists (`lx_size`, Lemma 2.3, `#pts ≤ 10 · 2^μ + 8`);
3. the splice precondition (`LvlCtx.ok`, `keyBkt_le`, `codeLe_of_keyBkt`, `bcnt_le_four`);
4. the family after the splice (`LvlCtx.step`, `LvlCtx.down`, `LvlCtx.count`).
-/

namespace Chazelle.Core.DrvLM

@[expose] public section

open DrvR (regHost keyBkt)
open DownStep (stepFam)

/-- `2^(⌈βλ⌉+12) = 2 · 2^μ`. -/
theorem pow_lvl (lam : ℕ) : 2 ^ (Cost.ceilBeta lam + 12) = 2 * 2 ^ DrvR.nextLvl lam := by
  grind

/-- **The math of one level (D7).** -/
theorem levelMathSpec : DrvR.LevelMathSpec := by
  classical
  intro P L E reg lam hG hLne hL hperm hsort hdeg hwt hregs
  have_hQ
  have B : DrvB.BaseCtx P.sheared L E reg (decide P.sheared.LeftInside) :=
    ⟨hQ, (goodShear_epsOf hG.2).2.1, hL, hperm, hsort, by grind, hregs, decide_eq_true_iff⟩
  have hS : (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel
      P.sheared = Gran.lset P.sheared.interiorModel P.sheared L :=
    Gran.F_of_map (BuildNF.isNF_goodModel (auto Or.inr) hL hperm hsort).2.1
  have hγ := pow_lvl lam
  refine ⟨fun r hr => ?_, ?_⟩
  · -- 1. the hosts
    obtain ⟨h1⟩ := auto host_facts
    grind
  intro γ₀ M C NR γR Lx hγ₀ hreg
  -- the host facts of the regions
  have hH : ∀ r, r < (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions →
      (C r).P.Simple ∧ DownDrv.ExtractOK P.sheared (Gran.lset P.sheared.interiorModel P.sheared L)
        (reg r) (C r) := by
    intro r hr
    obtain ⟨hP, hs, hm, -⟩ := hreg r hr
    have h := auto DownMath.hostR1Spec P L E reg r
    obtain ⟨-, -, hsimp, -, -, -, hex⟩ := h
    refine ⟨by rw [hP]; omega, ?_⟩
    have := auto hex (C r)
    rw [hS] at this
    omega
  -- the abstract level
  have X : LvlCtx P.sheared L (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions reg C
      (fun r => (NR r).F (C r).model P.sheared) Lx DrvR.regCap
      (2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12)) := by
    refine ⟨hQ, hL, by rw [← hS]; omega, fun r hr => by rw [← hS]; exact hregs.1.1 r hr,
      hregs.1.2.1, fun U hU => hregs.1.2.2 U (by rw [hS]; omega), fun r hr => (hH r hr).2,
      fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨-, -, -, hcan, -, hhi, -⟩ := hreg r hr
      exact ⟨hcan.1.1, hcan.2.1, fun U hU => auto (hcan.2.2.1.1 U hU).trans⟩
    · obtain ⟨-, -, -, -, -, -, hkept, -⟩ := hreg r hr
      exact hkept
    · obtain ⟨-, -, -, -, -, -, -, hnd, -⟩ := hreg r hr
      omega
    · obtain ⟨-, -, -, -, -, -, -, -, hatt, -⟩ := hreg r hr
      omega
  -- the sizes
  have hsize : ∀ r, r < (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions →
      (Lx r).length * (γ₀ + 1) ≤ 140 * (DrvR.regCap + 2) * (2 * (C r).m + 1) := by
    intro r hr
    obtain ⟨-, -, -, hcan, hlo, -, hkept, hnd, -⟩ := hreg r hr
    exact auto lx_size (hH r hr).1 ⟨hcan.1.1, hcan.2.1, hcan.2.2.1⟩
  have hm : ∀ r, r < (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions →
      (C r).m + 1 = ((regHost (decide P.sheared.LeftInside) P.sheared.n
        (BuildNF.buildNF P.sheared.interiorModel P.sheared L E) r).pts P.sheared.n).length := by
    intro r hr
    obtain ⟨hP, -, hm, -⟩ := hreg r hr
    rw [hm, hP]
    simp [Host.poly, Polygon.n]
  refine ⟨fun r hr => ?_, X.ok, fun q _ => keyBkt_le _ _ _,
    fun q q' hq hq' h => auto codeLe_of_keyBkt, fun b => ?_, fun E' hperm' hsort' => ?_⟩
  · -- 3. the size of the kept lists
    have h2 := hm r hr
    have h4 := (auto host_facts).2.2.2
    calc (Lx r).length * (γ₀ + 1) ≤ 140 * (DrvR.regCap + 2) * (2 * (C r).m + 1) := (hsize r hr)
      _ ≤ 140 * (DrvR.regCap + 2) * (20 * 2 ^ DrvR.nextLvl lam + 17) :=
        auto Nat.mul_le_mul_left
  · -- the buckets
    exact auto bcnt_le_four _ hperm hsort hregs
      (fun r hr => (hreg r hr).2.2.2.2.2.2.2.2.2.2)
      (fun r hr => (hreg r hr).2.2.2.2.2.2.2.2.2.1) b
  · -- 4. the family after the splice
    rw [show (BuildNF.buildNF P.sheared.interiorModel P.sheared
        (L ++ (List.range (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions).flatMap
          Lx) E').F P.sheared.interiorModel P.sheared =
        stepFam P.sheared (Gran.lset P.sheared.interiorModel P.sheared L)
          (fun U => (NR (rOf (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions reg
            U)).F (C (rOf (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions
              reg U)).model P.sheared) by
        rw [Gran.F_of_map (BuildNF.isNF_goodModel (Or.inr ⟨P.sheared, hQ, rfl⟩) X.ok hperm' hsort').2.1,
          X.step], hS]
    refine ⟨Set.subset_union_left, X.down.2.1, X.down.2.2, X.count fun r hr => ?_⟩
    have h2 := hm r hr
    rw [pts_length B hr, hS] at h2
    rw [← h2]
    calc (Lx r).length * (γ₀ + 1) ≤ 140 * (DrvR.regCap + 2) * (2 * (C r).m + 1) := (hsize r hr)
      _ ≤ 140 * (DrvR.regCap + 2) * (2 * ((C r).m + 1)) := auto Nat.mul_le_mul_left
      _ = 280 * (DrvR.regCap + 2) * ((C r).m + 1) := by ring
