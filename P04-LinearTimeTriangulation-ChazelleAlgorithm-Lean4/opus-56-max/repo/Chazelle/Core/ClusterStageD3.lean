module

public import Chazelle.Auto
public import Chazelle.Core.ClusterStageD2
public import Chazelle.Core.ClusterPlace

/-!
# WP-I, part 55: stage D2 — the placement scan

`placeS` scans the preorder positions `p < N` and places the tail `v` of the dart `INV[p]` when
`FIRST[v] = INV[p]` (so `p` is the key of `v`) and `v` is not light. The result: the counters
`CNT[b]` are the ends of the blocks, `POS[v] = plPos v` and `ACT[plPos v] = v`.
-/

namespace Chazelle.Core.Cluster

open Machine Programs

@[expose] public section

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The placement scan.** -/
theorem placeS_exec {g : GV} {c : Config} (hw : WordsBounded W c) (hG : GR g c)
    {inv vert first lev hl blk key : ℕ → ℕ}
    (hinv : ∀ p, p < g.N → c.nmem (g.base 32 + p) = inv p)
    (hvW : ∀ p, p < g.N → g.bV + inv p < g.A0)
    (hvert : ∀ p, p < g.N → c.nmem (g.bV + inv p) = vert (inv p))
    (hvlt : ∀ p, p < g.N → vert (inv p) < g.μ)
    (hfst : ∀ v, v < g.μ → c.nmem (g.base 0 + v) = first v)
    (hlev : ∀ v, v < g.μ → c.nmem (g.base 3 + v) = lev v)
    (hlt : ∀ v, v < g.μ → lev v < g.μ) (hhl : ∀ l, l < g.μ → c.nmem (g.base 36 + l) = hl l)
    (hhl1 : ∀ l, l < g.μ → hl l ≤ 1) (hblk : ∀ l, l < g.μ → c.nmem (g.base 35 + l) = blk l)
    (hblt : ∀ l, l < g.μ → hl l ≠ 1 → blk l < g.μ)
    (hk1 : ∀ v, v < g.μ → key v < g.N ∧ inv (key v) = first v ∧ vert (first v) = v)
    (hk2 : ∀ p, p < g.N → first (vert (inv p)) = inv p → key (vert (inv p)) = p)
    (hcnt : ∀ b, b < g.μ → c.nmem (g.base 42 + b) = cntLt (blkOf g.μ lev hl blk) g.μ b)
    (hW : g.END ≤ W) :
    runs P W placeS c (32 * g.N + 4) c', WordsBounded W c' ∧
      PFr StDRG (PlMem g) c c' ∧
      PlInv g.μ (blkOf g.μ lev hl blk) key (g.base 42) (g.base 43) (g.base 44) c.nmem g.N
        c'.nmem := by
  have hU := g.U_ge; have hE := g.END_eq; have b42 := g.base_eq 42; have b43 := g.base_eq 43
  have b44 := g.base_eq 44; have b45 := g.base_eq 45; have b0 := g.base_eq 0
  have b3 := g.base_eq 3; have b32 := g.base_eq 32; have b35 := g.base_eq 35
  have b36 := g.base_eq 36
  set bo := blkOf g.μ lev hl blk with hbo
  have hbo_lt : ∀ v, v < g.μ → (bo v < g.μ ↔ hl (lev v) ≠ 1) := fun v hv => by
    simp only [hbo, blkOf]
    split_ifs with h
    all_goals grind
  unfold placeS
  have e1 := auto Exec.constN (P := P) hw 130860 0
  set c1 := { c with nreg := upd c.nreg 130860 0 } with hc1
  have f1 : PFr StDRG (PlMem g) c c1 :=
    ⟨by grind, rfl, rfl, rfl, by grind⟩
  have hG1 : GR g c1 := auto hG.frame
  obtain ⟨c', k, e, hk', hw', hi', hn', hf', hm'⟩ := auto forN (P := P) (W := W)
    (ri := 130860) (rn := 130014) (body := placeBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130860 = j ∧ c'.nreg 130014 = g.N ∧
      PFr StDRG (PlMem g) c c' ∧
      PlInv g.μ bo key (g.base 42) (g.base 43) (g.base 44) c.nmem j c'.nmem)
    g.N 30 _
    (fun j c3 hj ⟨hw3, hi3, hn3, hf3, hI3⟩ => by
      have keep : sameBelow (g.base 42) c3.nmem c.nmem := fun a ha =>
        hf3.2.2.2.2 a (by unfold PlMem; omega)
      set v := vert (inv j) with hv
      have hvμ : v < g.μ := hvlt j hj
      have hlv := hlt v hvμ
      set b := blk (lev v) with hb
      obtain ⟨c4, k4, e4, hk4, hw4, hf4, hi4, hm4⟩ := auto placeBody_exec (P := P) hw3 (hG.frame fun r hr => hf3.1 r (by
          unfold GRReg at hr; unfold StDRG; omega))
        (gg := inv j) (f := first v) (h := hl (lev v))
        (q := c3.nmem (g.base 42 + b)) hi3 hj
        _ _
        _ hvμ
        _
        _ (fun _ => hlv)
        _ _
        _ _
        (fun _ => rfl) fun hf hh => by
          rw [hI3.cnt b (auto hblt), ← show bo v = b by grind [blkOf], ← show key v = j from hk2 j hj hf, ← rk_eq_cB]
          have := rk_lt (bo := bo) (key := key) hvμ
          have := cntLt_succ bo g.μ (bo v); have := cntLt_le bo g.μ (bo v + 1)
          omega
      refine ⟨c4, k4, e4, hk4, hw4, hi4, by
        rw [auto hf4.1]; omega,
        hf3.trans (auto hf4.mono), ?_⟩
      rw [hm4]
      split_ifs with hc
      · have hbv : bo v = b := by grind [blkOf]
        have := hI3.step (by grind) (by omega) (by omega) hvμ (hk2 j hj hc.1) (by grind)
        rw [show c3.nmem (g.base 42 + b) = plPos g.μ bo key v by
            rw [← hbv, auto hI3.cnt]; unfold plPos; rw [rk_eq_cB, hk2 j hj hc.1], ← hbv]; omega
      · refine hI3.skip fun w hw hkw hbw => hc ?_
        have h1 := hk1 w hw
        have hwv : v = w := by rw [hv, ← hkw, h1.2.1, h1.2.2]
        rw [← hwv] at hbw
        refine ⟨?_, (hbo_lt v hvμ).1 hbw⟩
        rw [hwv, ← h1.2.1, hkw])
    (j₀ := 0) ⟨e1.wb_right, by grind, hG1.rN, f1, PlInv.zero hcnt⟩ (Nat.zero_le _)
  exact ⟨c', 1 + k, .seq e1 e, by omega, hw', hf', hm'⟩
