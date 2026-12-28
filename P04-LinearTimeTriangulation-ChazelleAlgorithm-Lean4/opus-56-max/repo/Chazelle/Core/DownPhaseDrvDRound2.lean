module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvDRound

/-!
# Down-phase restoration rounds (D8), part 12: helpers for one round

* `RF.base`: a relative frame for a larger base is one for a smaller base;
* `arcs_length_le`: `buildNF` has at most `2 K + 1` arcs;
* `chordListAt_robust`, `seg_robust`, `desc_robust`: facts read below the allocator are robust;
* `stateAt_of`: the level state from the splice's output.
-/

namespace Chazelle.Core

namespace DrvD

open Machine Programs BuildRam
open SortL (seg)

@[expose] public section

variable {B A A' k a n D : ℕ} {M : Model} {Q P : Polygon} {L : List (ℕ × ℕ × ℕ)} {m m₀ : ℕ → ℕ}

theorem RF.base {B : Finset ℕ} {c c' : Config} (h : Restore.RF B A c c' k)
    (hA : A' ≤ A) : Restore.RF B A' c c' k :=
  ⟨h.1, h.2.1, fun a ha => auto h.2.2.1 a, fun a ha => auto h.2.2.2.1 a,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- `buildNF` has at most `2 K + 1` arcs. -/
theorem arcs_length_le {E : List ℕ}
    (hE : E.length = 2 * L.length) : (BuildNF.buildNF M Q L E).arcs.length ≤ 2 * L.length + 1 := by
  grind [Core.Model.gapStarts, BuildNF.arcList, BuildNF.buildNF]

theorem chordListAt_robust
    (h : ChordListAt m A L) (hB : A + 3 * L.length ≤ B) :
    Robust B m (fun m' => ChordListAt m' A L) := by
  intro m' hm' i hi
  obtain ⟨a1⟩ := h i hi
  grind

theorem seg_robust (hB : a + n ≤ B) :
    Robust B m (fun m' => seg m' a n = seg m a n) :=
  fun m' hm' => auto SortL.seg_congr

theorem desc_robust
    (hwf : ModelDescWF P A m₀ D) (hM : ModelDescAt m₀ D P.sheared M)
    (hm : sameBelow A m m₀) (hA : A ≤ A') :
    Robust A' m (fun m' => ModelDescAt m' D P.sheared M) := fun m' hm' =>
  (Gran.desc_agree' hwf hM (by grind)).1

end

end DrvD

end Chazelle.Core

namespace Chazelle.Core

namespace DrvD

open Machine Programs BuildRam
open SortL (seg)

@[expose] public section

/-- The region-loop data of a round. -/
def renvOf (E : DEnv) (L : List (ℕ × ℕ × ℕ)) (Ev : List ℕ) (reg : ℕ → Set Point) (B₀ H : ℕ) :
    REnv :=
  ⟨E.P, E.W, L, Ev, reg, E.A₀, E.m₀, B₀, E.MD, H, E.γ, E.d0, E.ctx, E.sF, E.κf, E.F, E.G, E.Hc,
    E.X⟩

set_option maxHeartbeats 16000000 in
/-- **The first part of a round**: header, reservation, set-up of the region loop. -/
theorem round_A {E : DEnv} (hE : DGood E) {t : ℕ} {c : Config} (hI : RInv E t c)
    (ht : t < E.d0) {L : List (ℕ × ℕ × ℕ)} {Ev : List ℕ} (hSt : DrvR.StateAt E.P c L Ev)
    (hdeg : E.M.DegLe ((BuildNF.buildNF E.M E.Q L Ev).F E.M E.Q) (max 4 (E.d0 - t)))
    (hsg : E.M.Semigranular ((BuildNF.buildNF E.M E.Q L Ev).F E.M E.Q) E.γ)
    (hcnt : L.length + 1 ≤ 2 ^ t * (E.K₀ + 1)) {reg : ℕ → Set Point}
    (hregs : E.M.NFRegs E.Q (BuildNF.buildNF E.M E.Q L Ev) reg) :
    ∃ c₃ k, (∀ rest c' k', Exec E.P E.W rest c₃ c' k' →
        Exec E.P E.W (hdS ;; resS ;; midS ;; rest) c c' (k + k')) ∧
      RGood (renvOf E L Ev reg (c.nreg ALLOC) (c.nreg 210005)) c₃ ∧
      Restore.RF DrvR.drvBands E.A₀ c c₃ k ∧ k ≤ 8 * (L.length + 1) + 25 ∧
      c₃.nreg ALLOC = c.nreg ALLOC + 5 * (L.length + 1) ∧
      (agreesOn q c₃ c, (210000 ≤ q ∧ q < 216012) ∨ (216034 ≤ q ∧ q < 220000) ∨ q = 230001) ∧ c₃.nmem = c.nmem := by
  obtain ⟨hD6, hDa, hK, hLb, hLa, hEb, hEa, hok, hperm, hsort, hNW⟩ := hSt
  simp_rd_3
  set B₀ := c.nreg ALLOC with hB₀
  set H := c.nreg 210005 with hH
  set N := BuildNF.buildNF E.M E.Q L Ev with hN
  set R := L.length + 1 with hR
  have hareas := Gran.nf_areas hNW
  have hRN : N.regions.length = R := by simp [hN, BuildNF.buildNF, hR]
  have hroom : B₀ + E.Br + 2 ≤ E.W := by
    have := hI.room
    have : E.Br + 2 ≤ (E.d0 - t) * (E.Br + 2) := auto Nat.le_mul_of_pos_left
    omega
  have hBr : 40 + (E.Bf + 10) * E.Kc ≤ E.Br := by unfold DEnv.Br; omega
  have hBfR : (E.Bf + 10) * R ≤ (E.Bf + 10) * E.Kc := Nat.mul_le_mul_left _ (by
      unfold DEnv.Kc
      calc R ≤ 2 ^ t * (E.K₀ + 1) := hcnt
        _ ≤ 2 ^ E.d0 * (E.K₀ + 1) := Nat.mul_le_mul_right _ (auto Nat.pow_le_pow_right _ ht.le))
  obtain ⟨c₁, k₁, e₁, hk₁, a12, a17, a13, a14, a15, a16, a18, a21, a20, a23, f₁⟩ :=
    auto hdS_exec (P := E.P) c hI.wb (H := H) rfl hI.r02 hI.r05
  have w₁ := e₁.wb_right
  have g₁ : agreesOn q c₁ c, ¬ (216012 ≤ q ∧ q ≤ 216033) := by grind
  have m₁ := f₁.2.2.1
  rw [hNW.nfAt.2.2.1, hRN] at a13
  rw [hNW.nfAt.2.1] at a17
  -- 2. the reservation
  obtain ⟨c₂, k₂, e₂, hk₂, A₂, r23, f₂, RF₂⟩ := auto resS_exec (P := E.P) w₁ a13 a23
    (by rwd [g₁, hI.r02]) _ E.A₀
  have w₂ := e₂.wb_right
  have g₂ : keeps c₂ c₁ [216023, 9999] := fun q h1 h2 =>
    auto f₂.1 q
  have m₂ := f₂.2.2.1
  rw [show c₁.nreg ALLOC = B₀ from (by grind)] at A₂
  -- 3. the set-up
  obtain ⟨c₃, k₃, e₃, hk₃, b19, b22, b30, b31, f₃⟩ := auto midS_exec (P := E.P) c₂ w₂ (R := R)
    (B := B₀) (RB := c.nmem (H + 5)) _
    _
    _
    (by rwd [g₂, g₁, hI.r05]) _
    (by have := hareas.2.2.1 0 (by grind [NF.nRegions])
        omega)
  have g₃ : keeps c₃ c₂ [216019, 216022, 216030, 216031, 216033] := by grind
  have m₃ : c₃.nmem = c.nmem := by grind
  have A₃ : c₃.nreg ALLOC = B₀ + 5 * R := by
    grind
  -- the kept registers
  have K3 : agreesOn q c₃ c, (210000 ≤ q ∧ q < 216012) ∨ (216034 ≤ q ∧ q < 220000) ∨ q = 230001 := fun q hq => by
    rwd [g₃,
      g₂, g₁]
  refine ⟨c₃, k₁ + (k₂ + k₃), fun rest c' k' h => (Exec.seq e₁ (Exec.seq e₂ (Exec.seq e₃ h))).cast
    (by ring), ?_, (rf_of_frameB (fun r hr => by
        simp only [decide_eq_true_eq] at hr
        exact ⟨mem_drvBands (by omega) (by omega), by grind⟩) f₁).trans (RF₂.trans (rf_of_frameB (fun r hr => by
        simp only [decide_eq_true_eq] at hr
        exact ⟨mem_drvBands (by omega) (by omega), by unfold ALLOC; omega⟩) f₃)), by omega, A₃, K3, m₃⟩
  -- the region-loop facts
  have hk3 : agreesOn q c₃ c, q < 216012 → 210000 ≤ q := fun q h1 h2 =>
    auto K3 q
  refine ⟨hE.hF, hE.hG, hE.hWh, hE.hX, hE.hcap, hI.alloc, hE.hwf, hE.hMD, hok, hperm, hsort, hregs,
    Model.DegLe.mono _ hdeg (max_le hE.hd0 (Nat.sub_le _ _)), hsg, by grind [renvOf], fun a ha => by rw [m₃]; exact hI.low a ha,
    e₃.wb_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · show c₃.nreg 210001 = E.MD; rwd [hk3, hI.r001]
  · show c₃.nreg 216000 = E.d0; rwd [hk3, hI.r00]
  · show c₃.nreg 216001 = E.γ; rwd [hk3, hI.r01]
  · rwd [hk3, hI.r02]
  · rwd [hk3, hI.r03]
  · rwd [hk3, hI.r04]
  · rwd [hk3, hI.r05]
  · rwd [hk3, hI.r06]
  · grind [renvOf]
  · grind [REnv.R, renvOf]
  · grind [renvOf]
  · grind [renvOf]
  · grind [renvOf]
  · grind [renvOf, REnv.A]
  · grind [renvOf]
  · show c₃.nreg 216019 = B₀ + 3 * R; omega
  · grind
  · grind [renvOf]
  · show c₃.nreg 216022 = B₀ + 3 * R; omega
  · omega
  · grind [renvOf]
  · show c₃.nreg 230001 = E.ctx; rwd [K3, hI.rctx]
  · grind [REnv.R, renvOf, REnv.BK]
  · show c₃.nreg ALLOC + (E.Bf + 2) * R + 2 ≤ E.W
    rw [A₃]
    have : (E.Bf + 10) * R = (E.Bf + 2) * R + 8 * R := by ring
    omega
