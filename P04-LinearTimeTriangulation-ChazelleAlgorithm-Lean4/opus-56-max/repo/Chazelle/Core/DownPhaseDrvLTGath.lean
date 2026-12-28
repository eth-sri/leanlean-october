module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvLTLoop

/-!
# Down-phase level tail (D12), part 5: the gather

**`gather_exec`**: `gatherS` writes the gathered list `L₂ = Lx 0 ++ … ++ Lx (R-1)` at the entry
allocator `A₀` and its buckets at `A₀ + 3 K₂`, reserves `5 K₂` words, and sets the arguments of
the splice (`210020 … 210024`).
-/

namespace Chazelle.Core.DrvLT

open Machine Programs BuildRam
open SortL (seg)

@[expose] public section

theorem nRegions_build (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) :
    (BuildNF.buildNF M Q L E).nRegions = L.length + 1 := by
  simp [NF.nRegions, BuildNF.buildNF]

set_option maxHeartbeats 4000000 in
/-- **The gather.** -/
theorem gather_exec {G : GEnv} (hG : GGood G) {c : Config} (hw : WordsBounded G.W c)
    (hA : c.nreg ALLOC = G.A₀) (hm : c.nmem = G.m₀) (hr : c.nreg = G.r₀)
    (h12 : c.nreg 211012 = G.K₂) (h11 : c.nreg 211011 = G.R) (h09 : c.nreg 211009 = G.T)
    (h13 : c.nreg 211013 = G.Mx) {K : ℕ} (h03 : c.nreg 210003 = K) (hWK : 4 * K + 3 ≤ G.W)
    (hWM : 4 * G.Mx ≤ G.W) :
    ∃ e k, Exec G.P G.W gatherS c e k ∧ k ≤ 8 * G.K₂ + (35 * G.Mx + 32) * G.R + 26 ∧
      WordsBounded G.W e ∧
      e.nreg 210020 = G.A₀ ∧ e.nreg 210021 = G.K₂ ∧ e.nreg 210022 = G.A₀ + 3 * G.K₂ ∧
      e.nreg 210023 = 4 * K + 3 ∧ e.nreg 210024 = 4 * G.Mx ∧
      e.nreg ALLOC = G.A₀ + 5 * G.K₂ ∧
      (agreesOn r e c, BL r = false → r ≠ ALLOC) ∧
      (∀ a, a < G.A₀ → e.nmem a = G.m₀ a) ∧
      ChordListAt e.nmem G.A₀ (G.flat G.R) ∧
      (∀ q, q < 2 * G.K₂ →
        e.nmem (G.A₀ + 3 * G.K₂ + q) = DrvR.keyBkt G.Q G.N (DrvR.endPos (G.flat G.R) q)) ∧
      Restore.RF DrvR.drvBands G.A₀ c e k := by
  have hroom := hG.room
  -- 1. constants
  obtain ⟨c₁, k₁, x₁, hk₁, i00, i01, i34, i10, i11, f₁⟩ :=
    auto ltInit_exec (P := G.P) c
  have g₁ : agreesOn r c₁ c, ¬ (r = 211100 ∨ r = 211101 ∨ r = 210034 ∨ r = 211110 ∨ r = 211111) := by grind
  have A₁ : c₁.nreg ALLOC = G.A₀ := by grind
  -- 2. the reservation
  obtain ⟨c₂, k₂, x₂, hk₂, A₂, j11, f₂, RF₂⟩ := auto ltRes_exec (P := G.P) x₁.wb_right (K₂ := G.K₂)
    _ i11 i00 _ G.A₀
  rw [A₁] at A₂
  have g₂ : keeps c₂ c₁ [211111, 9999] := by grind
  obtain ⟨c₃, k₃, x₃, hk₃, s12, s13, s14, s30, s31, f₃⟩ := auto ltMid_exec (P := G.P) c₂ x₂.wb_right
    (K₂ := G.K₂) (A := G.A₀) (T := G.T)
  have g₃ : agreesOn r c₃ c₂, ¬ (r = 211147 ∨ (211112 ≤ r ∧ r ≤ 211114) ∨ r = 211130 ∨ r = 211131) := by grind
  have back : agreesOn r c₃ c, BL r = false → r ≠ ALLOC := by
    grind
  have I0 : LInv G 0 c₃ := by
    refine ⟨x₃.wb_right, s30, ?_, by omega, ?_, ?_, ?_, ?_, s12, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      Nat.zero_le _⟩
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind [GEnv.flat]
    · grind [GEnv.flat]
    · grind
    · grind
    · grind
    · grind [ChordListAt, GEnv.flat]
    · intro q hq; grind [GEnv.flat]
  -- 4. the loop
  obtain ⟨c₄, k₄, x₄, I₄, RF₄, hk₄⟩ := loop_exec hG I0
  -- 5. the arguments
  obtain ⟨c₅, k₅, x₅, hk₅, v20, v21, v22, v23, v24, m₅, f₅⟩ := ltArgs_exec (P := G.P) c₄ I₄.wb I₄.r10
    (by rwd [I₄.keep, ← hr, h12]) I₄.r12
    (by rwd [I₄.keep, ← hr, h03])
    (by rwd [I₄.keep, ← hr, h13]) I₄.r01 hWK hWM
  have g₅ : agreesOn r c₅ c₄, ¬ ((210020 ≤ r ∧ r ≤ 210024) ∨ r = 211150 ∨ r = 211151) := by grind
  -- frames
  refine ⟨c₅, k₁ + (k₂ + (k₃ + (k₄ + k₅))), Exec.seq x₁ (Exec.seq x₂ (Exec.seq x₃
    (Exec.seq x₄ x₅))), by omega, x₅.wb_right, v20, v21, v22, v23, v24, ?_, ?_, ?_, ?_, ?_,
    (DrvD.rf_of_frameB (fun r hr => by
        simp only [decide_eq_true_eq] at hr
        exact ⟨auto DrvD.mem_drvBands, by grind⟩) f₁).trans (RF₂.trans ((DrvD.rf_of_frameB (fun r hr => by
        simp only [decide_eq_true_eq] at hr
        exact ⟨auto DrvD.mem_drvBands, by grind⟩) f₃).trans (RF₄.trans (DrvD.rf_of_frameB (fun r hr => by
        simp only [decide_eq_true_eq] at hr
        exact ⟨auto DrvD.mem_drvBands, by grind⟩) f₅))))⟩
  · rwd [g₅, I₄.alloc]
  · intro r hb hra
    rw [auto g₅ r, I₄.keep r hb hra, ← hr]
  · intro a ha; rw [m₅, I₄.low a ha]
  · rw [m₅]; exact I₄.list
  · intro q hq; rw [m₅]; exact I₄.bkt q (by unfold GEnv.K₂ at hq; omega)
