module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoAsm4

/-!
# The sweep RAM (WP-D), the assembly (piece I), part 5: `asmGoal`

**`asmGoal : AsmGoal`**: `SweepSpecH` from stages 2/3 (`SweepEvSpec`), a side-0 initialisation
(`InitSpec`) and the query loop (`LoopSpec`), with the program `asmProg` and the constant
`asmK κE κ0 κL D = κE D + 238 κ0 D + 10 κL D + 1000`.
-/

namespace Chazelle.Core.SweepIo

open Machine SweepRam

@[expose] public section

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
/-- **The assembly of the sweep.** -/
theorem asmGoal : AsmGoal := by
  intro hEv init0 Aux κ0 hInit hLoop
  obtain ⟨evMk, κE, hEv⟩ := hEv
  obtain ⟨loopS, κL, hL⟩ := hLoop
  refine ⟨fun sh => asmProg (evMk sh) init0 (loopS sh), asmK κE κ0 κL, ?_⟩
  intro sh Bs F X Ok hXl hBs hsh P W c hw hpre hroom
  obtain ⟨hG, hWh, hX, hcap, h7, hJWF, H, J, N₁, N₂, L, hJ, hP, hOk₁, hOk₂, hNW₁, hNW₂, hNF₁,
    hNF₂, hdeg₁, hdeg₂, hsg₁, hsg₂, hLn, hLm, hLat, hq, hend, hht⟩ := hpre
  beta_reduce at hroom
  -- abbreviations
  have hK₁ : c.nmem (rd c bSweep 3) = N₁.nChords := hNW₁.nfAt.1
  have hK₂ : c.nmem (rd c bSweep 4) = N₂.nChords := hNW₂.nfAt.1
  obtain ⟨b3, -⟩ := Restore.nf_bounds hNW₁
  obtain ⟨b4, -⟩ := Restore.nf_bounds hNW₂
  set A₀ := c.nreg ALLOC with hA₀
  set n₁ := N₁.nChords + N₂.nChords + 1 with hn₁
  set nT := n₁ + L.length with hnT
  set f := F (rd c bSweep 5) with hf
  set D := rd c bSweep 6 with hD
  set Λ := Nat.clog 2 nT with hΛ
  have eT : c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + rd c bSweep 9 + 1 = nT := by
    omega
  rw [eT] at hroom
  have hroomK : A₀ + (κE D + 238 * κ0 D + 10 * κL D + 1000) * nT * (f + Λ + 1) ≤ W := hroom
  clear hroom
  have hl₁ : Nat.clog 2 n₁ ≤ Λ := auto clog_mono
  have b3' : c.nreg (sw 3) + 7 < A₀ := b3
  have b4' : c.nreg (sw 4) + 7 < A₀ := b4
  have hK₁' : c.nmem (c.nreg (sw 3)) = N₁.nChords := hK₁
  have hK₂' : c.nmem (c.nreg (sw 4)) = N₂.nChords := hK₂
  have hLm' : c.nreg (sw 8) + 3 * L.length ≤ A₀ := hLm
  have hWm : 2 * J.whole.m + 7 ≤ W := by
    have := MergeAsm.chain_m_le hJWF.2.2.1 hJ.2.2
    grind
  have hnar₁ := SweepEv.arcsTask J.left P.sheared N₁ hP hNF₁
  -- 1. save the side
  obtain ⟨c₁, k₁, e₁, hk₁, p99, p7, pr, pm, prr, prm, po⟩ := preS_exec (P := P) c hw
  have p : ∀ j, j ≠ 99 → j ≠ 7 → c₁.nreg (sw j) = c.nreg (sw j) := fun j h1 h2 =>
    auto pr
  have pA : c₁.nreg ALLOC = A₀ := auto pr
  -- 2. stage 0
  obtain ⟨c₂, k₂, e₂, hk₂, hSt0, hF₂⟩ := auto initS_exec c₁ e₁.wb_right
    _
    (by rwd [pm, p, p, p]
        exact hJ)
    (by rwd [pm, pA, p, p,
        p]; exact hJWF)
  have hSt0S₂ := SweepEv.st0S_of_st0 hSt0 p7
  obtain ⟨s90, s91, -, -, slo, sA, sJ, sJWF, -, sw20, -, sw21, -⟩ := hSt0
  have e2 : ∀ j, j < 20 → j ≠ 7 → c₂.nreg (sw j) = c.nreg (sw j) := by grind
  have m2 : sameBelow A₀ c₂.nmem c.nmem := by grind
  -- 3. stages 2/3
  have r2 : ∀ j, j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 10 → rd c₂ bSweep j = rd c bSweep j :=
    fun j hj => auto e2 j
  have eK2 : c₂.nmem (rd c₂ bSweep 3) + c₂.nmem (rd c₂ bSweep 4) + 1 = n₁ := by
    grind
  have hc3 : SweepEv.cost κE F P c₂ = κE D * n₁ * (f + Nat.clog 2 n₁ + 1) := by
    grind [SweepEv.cost]
  have room3 := auto asm_cost (κE := κE D) (κ0 := κ0 D) (κL := κL D) (f := f) (Λ := Λ)
    (l₁ := Nat.clog 2 n₁) (n₁ := n₁) (nT := nT) (K₁ := N₁.nChords) (K₂ := N₂.nChords)
    (Lq := L.length) (S := 0) (Lg := 0) (TLR := 0) (A₁ := 0) (k₂ := 220)
    (k₃ := κE D * n₁ * (f + Nat.clog 2 n₁ + 1)) (k₄ := 0) (k₅ := 0) (k₇ := 0) rfl rfl hl₁
    _ _ _ _ le_rfl le_rfl _ (Nat.zero_le _)
    (Nat.zero_le _)
  obtain ⟨c₃, k₃, e₃, hk₃, hPost, hF₃⟩ := auto hEv sh Bs F X Ok hXl hBs hsh P W c₂ e₂.wb_right (by
      refine ⟨hG, hWh, ?_, ?_, sJWF, H, J, N₁, N₂, sJ, hP, hOk₁, hOk₂, ?_, ?_, hNF₁, hNF₂, ?_, ?_,
        ?_, ?_, hSt0S₂⟩
      · rwd [r2]
        exact auto X.mono _ _ _ _ _ _ (X.local_ _ _ _ _ _ (fun a ha => (m2 a ha).symm) hX)
      · rw [r2 5 (by simp), r2 10 (by simp), auto hXl]; omega
      · rwd [r2]; exact (Robust.transport hNW₁ m2).mono (by omega)
      · rwd [r2]; exact (Robust.transport hNW₂ m2).mono (by omega)
      all_goals grind)
  rw [hc3] at hk₃
  obtain ⟨keep, -, b200', -, b300', -, b302', hS16, hL16, hOut⟩ := hPost
  rw [eK2] at hS16 hL16
  rw [show c₂.nmem (rd c₂ bSweep 4) = N₂.nChords by rwd [r2, m2, hK₂]]
    at b302'
  have m3 : sameBelow A₀ c₃.nmem c.nmem := fun a ha =>
    (auto hF₃.2.2.1 a).trans (m2 a ha)
  have A3 := hF₃.2.2.2.2.2.1
  have A3' := hF₃.2.2.2.2.2.2
  have e3 : ∀ j, j < 20 → j ≠ 7 → c₃.nreg (sw j) = c.nreg (sw j) := fun j hj h =>
    (auto keep j).trans (e2 j hj h)
  -- 4. the initialisation of the answers
  have room4 := auto asm_cost (κE := κE D) (κ0 := κ0 D) (κL := κL D) (f := f) (Λ := Λ)
    (l₁ := Nat.clog 2 n₁) (n₁ := n₁) (nT := nT) (K₁ := N₁.nChords) (K₂ := N₂.nChords)
    (Lq := L.length) (S := 0) (Lg := 0) (TLR := 0) (A₁ := 0) (k₂ := k₂) (k₃ := k₃)
    (k₄ := 100 + 6 * (Nat.clog 2 n₁ + 6)) (k₅ := 0) (k₇ := 0) rfl rfl hl₁
    _ _ _ _ hk₂ hk₃ le_rfl (Nat.zero_le _) (Nat.zero_le _)
  have hF2A := hF₂.2.2.2.2.2.2
  obtain ⟨c₄, k₄, e₄, hk₄, hF₄, hCs, hside, z30, z31, z0, zq, z6, zl, tb, ta, t64, tle, ttab, m4,
    r4⟩ := auto ansInit_exec (P := P) c₃ e₃.wb_right (n := n₁)
      (by rwd [keep, s90]) (by rwd [keep, s91])
      (by rwd [keep]; have := sw20.1; omega)
      (by rwd [keep]; have := sw21.1; omega)
      (by rw [auto e3 3]; omega) (by rw [auto e3 4]; omega)
  have hAE₄ : AEnv P W X Ok J H N₁ N₂ A₀ c₄ :=
    auto asm_aenv hXl hG hWh hX hcap hP hOk₁ hOk₂ hNW₁ hNW₂ hNF₁ hNF₂ hdeg₁ hdeg₂ hsg₁ hsg₂ hWm
      (st0S_transport hSt0S₂ (fun j hj _ => auto keep j) hF₃.2.2.1 A3) (hOut H J N₂ sJ
      (by rwd [r2]; exact NFWithin.nfAt (Robust.transport hNW₂ m2)) hNF₂) b200' b300' b302' hS16 hL16 fun j hj => auto e3 j
  have e4 : ∀ j, j < 20 → j ≠ 7 → c₄.nreg (sw j) = c.nreg (sw j) := fun j hj h =>
    (auto r4 j).trans (e3 j hj h)
  have e4r : ∀ j, (j = 201 ∨ j = 301) → c₄.nreg (sw j) = c₃.nreg (sw j) := fun j hj =>
    auto r4 j
  -- 5. the side-0 initialisation
  have hc5 : κ0 (c₄.nreg (sw 6)) * (rd c₄ bSweep 201 + rd c₄ bSweep 301 + 2 * N₂.nChords + 1) *
      (c₄.nreg TLR + 1) = κ0 D * (rd c₃ bSweep 201 + rd c₃ bSweep 301 + 2 * N₂.nChords + 1) *
      (c₄.nreg TLR + 1) := by
    rwd [e4, show rd c₄ bSweep 201 = rd c₃ bSweep 201 from e4r 201 (by simp),
      show rd c₄ bSweep 301 = rd c₃ bSweep 301 from e4r 301 (by simp)]
    rfl
  have room5 := auto asm_cost (κE := κE D) (κ0 := κ0 D) (κL := κL D) (f := f) (Λ := Λ)
    (l₁ := Nat.clog 2 n₁) (n₁ := n₁) (nT := nT) (K₁ := N₁.nChords) (K₂ := N₂.nChords)
    (Lq := L.length) (S := rd c₃ bSweep 201) (Lg := rd c₃ bSweep 301) (TLR := c₄.nreg TLR)
    (A₁ := 0) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
    (k₅ := κ0 D * (rd c₃ bSweep 201 + rd c₃ bSweep 301 + 2 * N₂.nChords + 1) * (c₄.nreg TLR + 1))
    (k₇ := 0) rfl rfl hl₁ hS16 hL16 tle _ hk₂ hk₃ hk₄ le_rfl (Nat.zero_le _)
  have hF4A := hF₄.2.2.2.2.2.2
  obtain ⟨c₅, k₅, e₅, hk₅, hF₅, hr₅, hAux₅⟩ := auto hInit.1 P W X Ok J H N₁ N₂ A₀ c₄ e₄.wb_right
  rw [hc5] at hk₅
  set c₆ := { c₅ with nreg := upd c₅.nreg (sw 11) (c₅.nreg ALLOC) } with hc₆
  have e₆ : Exec P W (.instr (.copyN (sw 11) ALLOC)) c₅ c₆ 1 := Exec.copyN e₅.wb_right (sw 11) ALLOC
  have r6 : agreesOn r c₆ c₅, r ≠ sw 11 := fun r hr => auto upd_other
  have A6 : c₆.nreg ALLOC = c₅.nreg ALLOC := r6 _ (by unfold sw ALLOC; omega)
  have e6 : ∀ j, j < 20 → j ≠ 7 → j ≠ 11 → c₆.nreg (sw j) = c.nreg (sw j) := fun j hj h h' => by
    rwd [r6 _ (by unfold sw; omega), hr₅, e4 j hj h]
  have A5 := hF₅.2.2.2.2.2.1
  have A5' := hF₅.2.2.2.2.2.2
  have m6 : sameBelow A₀ c₆.nmem c.nmem := fun a ha => by
    rwd [hF₅.2.2.1, m4, m3 a ha]
  have hTL6 : c₆.nreg TLR = c₄.nreg TLR := by
    exact auto hr₅ 601
  have hlc : loopCost κL F c₆ N₁ L = κL D * (L.length + 1) * (f + c₄.nreg TLR + 1) +
      κL D * (N₁.arcs.length + 1) * (f + 1) := by
    unfold loopCost
    rwd [hTL6, e6, e6]
    rfl
  have room7 := auto asm_cost (κE := κE D) (κ0 := κ0 D) (κL := κL D) (f := f) (Λ := Λ)
    (l₁ := Nat.clog 2 n₁) (n₁ := n₁) (nT := nT) (K₁ := N₁.nChords) (K₂ := N₂.nChords)
    (Lq := L.length) (S := rd c₃ bSweep 201) (Lg := rd c₃ bSweep 301) (TLR := c₄.nreg TLR)
    (A₁ := N₁.arcs.length) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
    (k₇ := κL D * (L.length + 1) * (f + c₄.nreg TLR + 1) +
      κL D * (N₁.arcs.length + 1) * (f + 1)) rfl rfl
  obtain ⟨c₇, k₇, e₇, hk₇, hI₇, hfr₇, R, hRl, hR11, hRat, hSees⟩ :=
    auto hL sh Bs F X Ok hsh hBs hXl P W c₆ J H N₁ N₂ A₀ L (rd c bSweep 7) (by
      refine
        { hw := e₆.wb_right
          hA := (auto aenv_transport hXl (aenv_transport hXl hAE₄ (fun j hj _ hj' => hr₅ j hj hj') hF₅.2.2.1 hF₅.2.2.2.2.2.1) (fun j hj h11 _ => r6 _ (by unfold sw; omega)) fun _ _ => rfl)
          hi := h7
          hside := ?_
          hAux := fun _ => hInit.2 P J N₂ c₅ _ hAux₅
          hLn := by rwd [e6]; exact hLn
          hLm := by rw [auto e6 8, A6]; omega
          hLat := by
            rwd [e6]; exact chordList_keep hLat hLm m6
          hq := hq
          hht := hht
          hend := hend
          hres := by simp [c₆, upd]
          hTLR := by grind }
      rwd [r6 _ (by unfold sSide sw; omega), show sSide = sw 98 from rfl,
        hr₅, show sw 98 = sSide from rfl, hside,
        keep, show c₂.nreg (sw 99) = rd c bSweep 7 from (initS_keep99 e₂).trans p99])
  rw [hlc] at hk₇
  have A7' := hfr₇.2.2.2.2
  have h11 : c₇.nreg (sw 11) = c₆.nreg (sw 11) := hI₇.hin _ (by unfold IFix sw; omega)
  have v11 : c₆.nreg (sw 11) = c₅.nreg ALLOC := by simp [c₆, upd]
  refine ⟨c₇, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (1 + k₇))))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, ?_, ?_, ?_⟩
  · -- the cost
    beta_reduce
    rw [eT, hk₁]
    exact auto asm_cost (κE := κE D) (κ0 := κ0 D) (κL := κL D) (f := f) (Λ := Λ)
        (l₁ := Nat.clog 2 n₁) (n₁ := n₁) (nT := nT) (K₁ := N₁.nChords) (K₂ := N₂.nChords)
        (Lq := L.length) (S := rd c₃ bSweep 201) (Lg := rd c₃ bSweep 301) (TLR := c₄.nreg TLR)
        (A₁ := N₁.arcs.length) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅) (k₇ := k₇) rfl rfl
  · -- the postcondition
    intro H' J' L' hJ' hL9 hL8
    obtain rfl := junction_unique hJ hJ'
    obtain rfl := auto BuildNF.chordListAt_unique hLat hL8
    refine ⟨R, ?_, ?_, hRl, ?_, hSees⟩
    · show A₀ ≤ c₇.nreg (sw 11)
      omega
    · show c₇.nreg (sw 11) + 4 * L.length ≤ c₇.nreg ALLOC
      omega
    · show ResultListAt c₇.nmem (c₇.nreg (sw 11)) R
      grind
  · -- the frame
    refine_r_2
    · rw [hfr₇.1 r hr hra, r6 r (sw_band hr 11 (by omega)), hF₅.1 r hr hra, hF₄.1 r hr hra,
        hF₃.1 r hr hra, hF₂.1 r (bands_sub hr) hra, pr r (sw_band hr 99 (by omega))
        (sw_band hr 7 (by omega))]
    · rw [hfr₇.2.1 r hr]
      rw [hF₅.2.1 r hr, hF₄.2.1 r hr, hF₃.2.1 r hr, hF₂.2.1 r (bands_sub hr), prr]
    · rwd [hI₇.hm, m6 a ha]
    · rwd [hI₇.hrm]
      rwd [hF₅.2.2.2.1, hF₄.2.2.2.1, hF₃.2.2.2.1,
        hF₂.2.2.2.1, prm]
    · rw [hfr₇.2.2.1]
      rw [hF₅.2.2.2.2.1, hF₄.2.2.2.2.1, hF₃.2.2.2.2.1, hF₂.2.2.2.2.1, po]
    all_goals omega
