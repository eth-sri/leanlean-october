module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterInit

/-!
# WP-I, part 58: stage D — the placement, composed

`stageD`: `POS := μ` everywhere; `INV := FPRE⁻¹` (slot 32); the block sizes and starts
(`bcS`, `pfxS`); the placement scan `placeS`; `DF := 0`. The key of a vertex `v` is
`FPRE[FIRST[v]]`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {f lev hl blk : ℕ → ℕ}

/-- **Stage D.** -/
def stageD : Stmt := fillWith 130074 130011 130011 ;;
  block [.copyN 130800 130059, .copyN 130801 130062, .copyN 130802 130014] ;;
  invStmt ;; bcS ;; pfxS ;; placeS ;; fillWith 130078 130011 130009

/-- The memory written by stage D. -/
def DMem (g : GV) (a : ℕ) : Prop :=
  (g.base 32 ≤ a ∧ a < g.base 33) ∨ (g.base 42 ≤ a ∧ a < g.base 45) ∨
    (g.base 48 ≤ a ∧ a < g.base 49)

/-- An injective self-map of `[0, N)` is onto. -/
theorem surj_range {N : ℕ} (hlt : ∀ i, i < N → f i < N)
    (hinj : ∀ i j, i < N → j < N → f i = f j → i = j) : ∀ p, p < N → ∃ i, i < N ∧ f i = p := by
  intro p hp
  have := Finset.surjOn_of_injOn_of_card_le f (t := Finset.range N)
    (fun i hi => by grind)
    (fun i hi j hj h => by
      grind) le_rfl
  obtain ⟨i⟩ := this (by grind : p ∈ (Finset.range N))
  grind

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 8000000 in
/-- **Stage D.** -/
theorem stageD_exec {g : GV} {c : Config} (hw : WordsBounded W c) (hG : GR g c)
    (hpre_lt : ∀ i, i < g.N → c.nmem (g.base 29 + i) < g.N)
    (hpre_inj : ∀ i j, i < g.N → j < g.N → c.nmem (g.base 29 + i) = c.nmem (g.base 29 + j) →
      i = j)
    (hfst_lt : ∀ v, v < g.μ → c.nmem (g.base 0 + v) < g.N)
    (hvf : ∀ v, v < g.μ → c.nmem (g.bV + c.nmem (g.base 0 + v)) = v)
    (hvlt : ∀ i, i < g.N → c.nmem (g.bV + i) < g.μ) (hVA : g.bV + g.N ≤ g.A0)
    (hlev : ∀ v, v < g.μ → c.nmem (g.base 3 + v) = lev v)
    (hlt : ∀ v, v < g.μ → lev v < g.μ) (hhl : ∀ l, l < g.μ → c.nmem (g.base 36 + l) = hl l)
    (hhl1 : ∀ l, l < g.μ → hl l ≤ 1) (hblk : ∀ l, l < g.μ → c.nmem (g.base 35 + l) = blk l)
    (hblt : ∀ l, l < g.μ → hl l ≠ 1 → blk l < g.μ) (hW : g.END ≤ W) :
    runs P W stageD c (40 * (g.μ + g.N) + 40) c', WordsBounded W c' ∧
      PFr StDRG (DMem g) c c' ∧
      (∀ b, b < g.μ → c'.nmem (g.base 42 + b) = cntLt (blkOf g.μ lev hl blk) g.μ (b + 1)) ∧
      (∀ v, v < g.μ → c'.nmem (g.base 44 + v) = if blkOf g.μ lev hl blk v < g.μ then
        plPos g.μ (blkOf g.μ lev hl blk) (fun v => c.nmem (g.base 29 + c.nmem (g.base 0 + v))) v
        else g.μ) ∧
      (∀ v, v < g.μ → blkOf g.μ lev hl blk v < g.μ → c'.nmem (g.base 43 + plPos g.μ
        (blkOf g.μ lev hl blk) (fun v => c.nmem (g.base 29 + c.nmem (g.base 0 + v))) v) = v) ∧
      (∀ v, v < g.μ → c'.nmem (g.base 48 + v) = 0) := by
  have_hU_2
  have b0 := g.base_eq 0; have b3 := g.base_eq 3; have b29 := g.base_eq 29
  have b32 := g.base_eq 32; have b33 := g.base_eq 33; have b35 := g.base_eq 35
  have b36 := g.base_eq 36; have b42 := g.base_eq 42; have b43 := g.base_eq 43
  have b44 := g.base_eq 44; have b45 := g.base_eq 45; have b48 := g.base_eq 48
  have b49 := g.base_eq 49
  set bo := blkOf g.μ lev hl blk with hbo
  set key : ℕ → ℕ := fun v => c.nmem (g.base 29 + c.nmem (g.base 0 + v)) with hkey
  -- the memory reads survive every step
  have rd : ∀ c' : Config, PFr StDRG (DMem g) c c' →
      (sameBelow (g.base 32) c'.nmem c.nmem) ∧
      (∀ a, g.base 33 ≤ a → a < g.base 42 → c'.nmem a = c.nmem a) := by grind [PFr, DMem]
  unfold stageD
  -- POS := μ
  obtain ⟨c1, k1, x1, hk1, hw1, hf1, hz1⟩ := fillWith_exec (P := P) hw hG.one
    (auto hG.rbase 44) hG.rμ hG.rμ (by grind) (by grind)
    (by grind) (by omega) (by omega)
  have f1 : PFr StDRG (DMem g) c c1 := auto hf1.mono _
    fun a h => by unfold DMem; omega
  have hG1 := hG.frame fun r hr => auto f1.1 r
  -- the inversion
  obtain ⟨c2, k2, e2, hk2, hw2, h800, h801, h802, hf2, hm2⟩ : runsEq P W (block [.copyN 130800 130059, .copyN 130801 130062, .copyN 130802 130014]) c1 3 c2,
    WordsBounded W c2 ∧ c2.nreg 130800 = g.base 29 ∧ c2.nreg 130801 = g.base 32 ∧
      c2.nreg 130802 = g.N ∧ PFr StDRG (DMem g) c1 c2 ∧ c2.nmem = c1.nmem := by
    have r59 := auto hG1.rbase 29; have r62 := auto hG1.rbase 32; have rN := hG1.rN
    exec_block
    grind [PFr]
  have f2 := f1.trans hf2
  have rd2 := rd c2 f2
  obtain ⟨c3, k3, e3, hk3, hw3, hf3, hinv3⟩ := invStmt_exec (P := P) hw2 (hG.frame fun r hr => auto f2.1 r).one h800 h801 h802
    (fun i hi => by rwd [rd2.1]; grind)
    (fun i j hi hj h => hpre_inj i j hi hj (by rwa [auto rd2.1, auto rd2.1] at h))
    (by omega) (by omega) (by omega) (by omega)
  have f3 := f2.trans (auto hf3.mono _ fun a h => by unfold DMem; omega)
  have rd3 := rd c3 f3
  set inv : ℕ → ℕ := fun p => c3.nmem (g.base 32 + p) with hinvd
  have hinvpre : ∀ i, i < g.N → inv (c.nmem (g.base 29 + i)) = i := fun i hi => by
    have := hinv3 i hi; rw [auto rd2.1] at this; omega
  have hinv_lt : ∀ p, p < g.N → inv p < g.N ∧ c.nmem (g.base 29 + inv p) = p := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (surj_range hpre_lt hpre_inj) p hp
    grind
  -- block sizes and starts
  have hhl3 : ∀ l, l < g.μ → c3.nmem (g.base 36 + l) = hl l := fun l hl' => by
    rwd [rd3.2]; grind
  have hblk3 : ∀ l, l < g.μ → c3.nmem (g.base 35 + l) = blk l := fun l hl' => by
    rwd [rd3.2]; grind
  obtain ⟨c4, k4, e4, hk4, hw4, hf4, hcnt4⟩ := auto bcS_exec (P := P) hw3 (hG.frame fun r hr => auto f3.1 r) _ hlt hhl3 hhl1 hblk3
    hblt hW
  obtain ⟨c5, k5, e5, hk5, hw5, hf5, hcnt5⟩ := pfxS_exec (P := P) hw4 (hG.frame fun r hr => auto (f3.trans (auto hf4.mono _
        fun a h => by unfold DMem; omega)).1 r) hcnt4 hW
  have f5 := f3.trans (auto (hf4.trans hf5).mono _
    fun a h => by unfold DMem; omega)
  have hG5 := hG.frame fun r hr => auto f5.1 r
  have k35 : ∀ a, (a < g.base 42 ∨ g.base 42 + g.μ ≤ a) → c5.nmem a = c3.nmem a := fun a ha =>
    auto (hf4.trans hf5).2.2.2.2 a
  -- the placement
  obtain ⟨c6, k6, e6, hk6, hw6, hf6, hI6⟩ := placeS_exec (P := P) hw5 hG5 (inv := inv)
    (vert := fun i => c.nmem (g.bV + i)) (first := fun v => c.nmem (g.base 0 + v)) (key := key)
    (by grind)
    (by grind)
    (by grind)
    (fun p hp => auto hvlt)
    (by grind)
    (by grind) hlt
    (by grind) hhl1
    (by grind) hblt
    (by grind)
    (by grind)
    hcnt5 hW
  have f6 := f5.trans (auto hf6.mono _
    fun a h => by unfold PlMem at h; unfold DMem; omega)
  have hG6 : GR g c6 := hG.frame fun r hr => auto f6.1 r
  -- DF := 0
  obtain ⟨c7, k7, x7, hk7, hw7, hf7, hz7⟩ := fillWith_exec (P := P) hw6 hG6.one
    (auto hG6.rbase 48) hG6.rμ hG6.zero (by grind) (by grind)
    (by grind) (by omega) (by omega)
  have k67 : sameBelow (g.base 48) c7.nmem c6.nmem := fun a ha =>
    auto hf7.2.2.2.2 a
  have hnk : ∀ w, w < g.μ → key w < g.N := by grind
  refine ⟨c7, k1 + (k2 + (k3 + (k4 + (k5 + (k6 + k7))))),
    x1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; x7, by omega, hw7, f6.trans (auto hf7.mono _ fun a h => by unfold DMem; omega),
    fun b hb => ?_, fun v hv => ?_, fun v hv hbv => ?_, by omega⟩
  · rw [auto k67]; exact hI6.full hnk hb
  · rw [auto k67, hI6.pos v hv]
    by_cases h : bo v < g.μ
    · grind
    · rw [auto ite_eq_right, ite_eq_right h, auto k35]
      rw [auto hf3.2.2.2.2, hm2]
      grind
  · have := plPos_lt_μ (key := key) hv hbv
    rw [auto k67]; exact hI6.act v hv hbv (hnk v hv)
