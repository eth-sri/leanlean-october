module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPCalls
public import Chazelle.Core.DownPhaseDrvTMain

/-!
# Down-phase pieces (D4), part 10: the descriptor part of a piece

`frontS = cntS ; topS ; betaS ; descS`: the host count, the top offset (scan for `m ≤ 64`, the
grade table for a longer leaf), the orientation bit, and the model descriptor at the allocator.
`frontS_exec`: the descriptor describes the chain `C = ⟨H.poly Q, s, m⟩` of the host (its top
index and bit), within `1204 μ + 140000` steps.
-/

namespace Chazelle.Core.DrvP

open Machine Programs NFLoc SignK WalkKey

@[expose] public section

variable {r : ℕ}

/-- The registers written by the top computations (scan or grade table). -/
def Btp (r : ℕ) : Bool :=
  decide (50046 ≤ r ∧ r < 50080) || Bk r || decide (170000 ≤ r ∧ r < 170100) ||
    decide (r = 218013) || decide (218030 ≤ r ∧ r < 218050)

/-- The registers written by the count, the top and the bit. -/
def Ball (r : ℕ) : Bool := Bsc r || Btp r || Bbit r

attribute [grind =] Btp Ball

theorem bscan_btp (h : Bscan r = true) : Btp r = true := by
  grind

theorem frameB_mono {B B' : ℕ → Bool} {c c' : Config} (h : FrameB B c c')
    (hB : ∀ r, B r = true → B' r = true) : FrameB B' c c' := by
  grind

theorem ball_band (h : Ball r = true) : bandOf r ∈ DrvR.drvBands := by
  grind

theorem ball_false (h1 : r < 10000 ∨ 10500 ≤ r) (h2 : r < 50046 ∨ 50080 ≤ r)
    (h3 : r < 170000 ∨ 170100 ≤ r) (h4 : r < 218012 ∨ 218100 ≤ r) : Ball r = false := by
  grind

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The descriptor part of a piece.** -/
theorem frontS_exec {O : OracleIface} (c : Config) (hw : WordsBounded W c)
    (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (hgr : O.gradeCtx.holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (hm1 : 1 ≤ c.nreg 218002) {H : Host}
    (hH : Robust (c.nreg ALLOC) c.nmem fun m => HostAt m (c.nreg 218000) H)
    (hHA : c.nreg 218000 + 3 * H.length + 4 ≤ c.nreg ALLOC) (hl : H.length ≤ 64)
    (hwf : HostWF P.sheared.n H)
    (hsm : c.nreg 218001 + c.nreg 218002 + 1 ≤ (H.pts P.sheared.n).length)
    (hleaf : ¬ c.nreg 218002 < 65 → c.nreg 218002 ≤ 2 ^ c.nreg 218005 ∧
      c.nreg 218005 ≤ c.nmem (c.nreg 218008) ∧ c.nreg 218004 + c.nreg 218002 + 1 ≤ P.sheared.n ∧
      ∀ k, k ≤ c.nreg 218002 →
        (H.pts P.sheared.n).getD (c.nreg 218001 + k) (.vtx 0) = .vtx (c.nreg 218004 + k))
    (hroom : c.nreg ALLOC + 1204 * c.nreg 218005 + 140000 ≤ W)
    (CH : Chain) (hCH : CH.P = H.poly P.sheared) (hCs : CH.s = c.nreg 218001)
    (hCm : CH.m = c.nreg 218002) :
    ∃ c' k, Exec P W frontS c c' k ∧ k ≤ 1204 * c.nreg 218005 + 140000 ∧
      Frame DrvR.drvBands c c' k ∧
      c'.nreg 218010 = c.nreg ALLOC ∧ c'.nreg ALLOC = c.nreg ALLOC + 6 ∧
      (agreesOn r c' c, 218000 ≤ r → r < 218010) ∧
      (agreesOn r c' c, (r < 218000 ∨ 219000 ≤ r) → (r < 10000 ∨ 10500 ≤ r) → (r < 50046 ∨ 50080 ≤ r) →
        (r < 170000 ∨ 170100 ≤ r) → r ≠ ALLOC) ∧
      c'.nreg 218020 = 0 ∧ c'.nreg 218021 = 1 ∧ c'.nreg 218022 = 65 ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      c'.nmem (c.nreg ALLOC) = 0 ∧ c'.nmem (c.nreg ALLOC + 1) = c.nreg 218000 ∧
      c'.nmem (c.nreg ALLOC + 2) = CH.s ∧ c'.nmem (c.nreg ALLOC + 3) = CH.m ∧
      c'.nmem (c.nreg ALLOC + 4) = CH.topIdx ∧
      (c'.nmem (c.nreg ALLOC + 5) = 1 ↔ CH.sideBeta = true) := by
  rw [qof_n P] at hwf hsm hleaf
  obtain ⟨HB, hHB⟩ : ∃ HB, c.nreg 218000 = HB := by grind
  obtain_s_6
  obtain_μ
  rw [hHB] at hH hHA ⊢
  rw [hs] at hsm hleaf hCs
  rw [hm] at hm1 hsm hleaf hCm
  rw [hμ] at hleaf hroom ⊢
  have E : ScE P W H c.nmem HB := ⟨hG, hW, hH.holds, hwf, hl, by omega⟩
  -- 1. the count
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, v12, v20, v21, v22, E₁⟩ := auto cntS_exec c hw
    (by rw [hHB]; exact hH.holds) _ E.hN
  rw [hHB] at E₁
  have g₁ : agreesOn r c₁ c, 218000 ≤ r → r < 218012 := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, E₂, hT, hTm⟩ : runs P W topS c₁ (1204 * μ + 129240) c₂,
    FrameB Btp c₁ c₂ ∧ HostEnv W HB H.length c.nmem c₂ ∧
      c₂.nreg 218013 = CH.topIdx ∧ c₂.nreg 218013 ≤ m := by
    unfold topS
    by_cases h64 : c₁.nreg 218002 < c₁.nreg 218022
    · have hm64 : m < 65 := by
        grind
      refine spec_ifLtN_true h64 ?_
      have a01 : c₁.nreg 218001 = s := by grind
      have a02 : c₁.nreg 218002 = m := by grind
      obtain ⟨c₂, k₂, e₂, hk₂, F₂, E₂, hT, hle, hlt⟩ := auto scanS_exec E c₁
      rw [a01, a02] at hle
      rw [a01] at hlt
      rw [a02] at hk₂ hT
      refine ⟨c₂, k₂, e₂, by omega, frameB_mono F₂ fun r hr => bscan_btp hr, E₂, ?_, hT⟩
      exact (hchain_topIdx hCH (by omega) (by omega)
        (by grind) (by grind)).symm
    · have hm64 : ¬ m < 65 := by
        grind
      refine spec_ifLtN_false h64 ?_
      obtain ⟨hμm, hμΛ, ham⟩ := hleaf hm64
      obtain ⟨c₂, k₂, e₂, hk₂, F₂, hT, hle⟩ := auto gTop_exec
        (s := ⟨c.nreg ALLOC, c.nmem, c.nreg 218008⟩) c₁ e₁.wb_right hG hW
        _ _ hgr
        _ _
        _ hμΛ
      rwd [g₁, hm] at hT hle
      rwd [g₁] at hle
      refine ⟨c₂, k₂, e₂, by omega, frameB_mono F₂ ((by grind)), by
          have g : agreesOn r c₂ c₁, 50060 ≤ r → r < 50070 := by grind
          exact ⟨e₂.wb_right, by rwd [g]; exact E₁.h60,
            by rwd [g]; exact E₁.h61,
            by rwd [g]; exact E₁.h67,
            by rwd [g]; exact E₁.h68,
            by rwd [g]; exact E₁.h69, by grind⟩, ?_, hT⟩
      refine (hchain_topIdx_leaf hCH (by omega) ((goodShear_epsOf hG.2).2.1) (a := c.nreg 218004)
        (by omega) (fun k hk => ?_) (by omega) (by grind)).symm
      grind [pt]
  have g₂ : agreesOn r c₂ c₁, 218000 ≤ r → r < 218013 := by grind
  have g₂' : agreesOn r c₂ c₁, 218020 ≤ r → r < 218023 := by grind
  -- 3. the bit
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, b₃, hb₃⟩ := auto betaS_exec E c₂
  rw [auto g₂ 218001, auto g₁ 218001, hs, hT] at hb₃
  have g₃ : agreesOn r c₃ c₂, 218000 ≤ r → r < 218014 := fun r h1 h2 =>
    auto F₃.1 r
  have g₃' : agreesOn r c₃ c₂, 218020 ≤ r → r < 218023 := fun r h1 h2 =>
    auto F₃.1 r
  have hβ : (c₃.nreg 218014 = 1 ↔ CH.sideBeta = true) := by
    rw [hb₃]
    rcases Nat.eq_zero_or_pos CH.topIdx with h0 | h0
    · rw [Brute.sideBeta_of_top_zero h0, h0]; simp
    · rwd [hchain_beta,
        hCs]
      grind
  -- 4. the descriptor
  have F₁₃ : FrameB Ball c c₃ :=
    (frameB_mono F₁ fun r hr => by grind).trans
      ((frameB_mono F₂ fun r hr => by grind).trans
        (frameB_mono F₃ fun r hr => by grind))
  have hA₃ : c₃.nreg ALLOC = c.nreg ALLOC := auto F₁₃.1
  obtain ⟨c₄, k₄, e₄, hk₄, v10, v99, r₄, rr₄, rm₄, o₄, ml₄, d0, d1, d2, d3, d4, d5⟩ :=
    auto descS_exec (P := P) c₃ e₃.wb_right
  rw [hA₃] at v10 v99 ml₄ d0 d1 d2 d3 d4 d5
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, v10, v99, fun r h1 h2 => ?_, fun r h1 h2 h3 h4 h5 => ?_, ?_,
    ?_, ?_, fun a ha => ?_, d0, ?_, ?_, ?_, ?_, ?_⟩
  · -- the frame
    have G₁ : Frame DrvR.drvBands c c₃ (k₁ + (k₂ + k₃)) :=
      auto DrvT.frame_drv ⟨F₁₃.1, F₁₃.2.1, F₁₃.2.2.2.1, F₁₃.2.2.2.2⟩ fun r hr => ball_band hr
    exact G₁.trans (show Frame DrvR.drvBands c₃ c₄ k₄ by
        refine ⟨fun r hr hra => ?_, by grind, fun a ha =>
            auto ml₄ a, by grind, o₄,
          by grind⟩
        refine r₄ r ?_ ?_ hra
        · rintro rfl; exact hr (by rw [DrvT.mem_drvBands]; unfold bandOf; omega)
        · rintro rfl; exact hr (by rw [DrvT.mem_drvBands]; unfold bandOf; omega)) |>.mono (by simp) (by omega)
  · rw [auto r₄ r, (show ∀ r, 218000 ≤ r → r < 218010 → c₃.nreg r = c.nreg r by grind) r h1 h2]
  · rwd [r₄, F₁₃.1 r (auto ball_false)]
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · rw [d5]; omega
