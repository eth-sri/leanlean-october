module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListG

/-!
# The model-generic shot list, part 2: the cutting block

`cutBG kc R ℓ` is the sweep's cutting block `ShotList.cutB` with the correction of the bit
`a < b` for two interior positions of one edge done by the key comparison `kc` (`offBG`)
instead of `offCmp`.  `cutBG_exec`: the pieces `levPieces` of the arc of level `ℓ` in the
registers of the next level, for any model `M` with a key comparison (`KeyG`).
-/

namespace Chazelle.Core.ShotListG

open Machine Programs SignK SweepPrim ShotList
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## Operations keep the context -/

variable {R i W ℓ K r : ℕ} {B Bk : ℕ → Bool} {Bo : Finset ℕ} {c c' : Config} {P : Polygon}
  {M : Model} {E : Config → Prop} {kc : ℕ → ℕ → ℕ → ℕ → Stmt}

/-- **A write set of the wrapper's blocks**: scratch registers of the caller's block (not the
inputs `R … R + 8`, not the constants `R + 30 … R + 35`) or registers of an operation. -/
def WrG (R : ℕ) (B : ℕ → Bool) : Prop :=
  ∀ r, B r = true → (R + 9 ≤ r ∧ r < R + 30) ∨ (R + 36 ≤ r ∧ r < R + 300) ∨
    (bandOf r ∈ oracleBands ∧ r ≠ ALLOC)

section
variable (hR : RegsOK R) (h : WrG R B)
include hR h

theorem WrG.alloc : B ALLOC = false := by
  cases hb : B ALLOC
  · rfl
  · have := h _ hb
    grind

theorem WrG.keep
    (hi : i < 9 ∨ (30 ≤ i ∧ i < 36)) : B (R + i) = false := by
  cases hb : B (R + i)
  · rfl
  · have := h _ hb
    rcases this with h1 | h1 | h1
    · omega
    · omega
    · exact absurd h1.1 (band_R hR (by omega))

theorem WrG.frameR
    (hBo : oracleBands ⊆ Bo) (hf : FrameB B c c') (k : ℕ) :
    FrameR Bo (fun r => R + 9 ≤ r ∧ r < R + 300) c c' k :=
  FrameR.of_frameB hf (fun r hr => by
    rcases h r hr with h1 | h1 | h1
    all_goals grind) (h.alloc hR) k

end

/-- **The operations' context survives** a register frame of the wrapper's blocks. -/
theorem KCtx.of_frameB (hR : RegsOK R)
 (hBo : oracleBands ⊆ Bo) (hS : Stable Bo W R E)
    (h : KCtx P W M R E c) (hw' : WordsBounded W c') (hf : FrameB B c c') (hB : WrG R B) :
    KCtx P W M R E c' := by
  obtain ⟨hE, hG, hHW, hMD⟩ := h
  have k : ∀ i, (i < 9 ∨ (30 ≤ i ∧ i < 36)) → c'.nreg (R + i) = c.nreg (R + i) := fun i hi =>
    hf.1 _ (hB.keep hR hi)
  have r0 : c'.nreg R = c.nreg R := by simpa using auto k 0
  have hA := hf.1 _ (hB.alloc hR)
  exact ⟨hS c c' 0 hE hw' (hB.frameR hR hBo hf 0), hG, hHW, by grind⟩

/-! ## The correction of `a < b` -/

/-- The correction of the bit `a < b` (`R + 100`) by the key comparison `kc`, when `a`, `b` are
interior positions of one edge. -/
def offBG (kc : ℕ → ℕ → ℕ → ℕ → Stmt) (R ℓ : ℕ) : Stmt :=
  .ifLtN (rL R ℓ) (rL R ℓ + 2) .skip (.ifLtN (rL R ℓ + 2) (rL R ℓ) .skip
    (.ifLtN (R + 30) (rL R ℓ + 1) (.ifLtN (R + 30) (rL R ℓ + 3)
      (kc (rL R ℓ) (rL R ℓ + 1) (rL R ℓ + 2) (rL R ℓ + 3) ;;
        .instr (.copyN (R + 100) 50210)) .skip) .skip))

/-- The registers written by `offBG`. -/
def BoffG (R : ℕ) (Bk : ℕ → Bool) (r : ℕ) : Bool := r == R + 100 || Bk r

attribute [grind =] BoffG

/-- **The correction of `a < b`**: afterwards the bit `R + 100` is the key order of `a`, `b`. -/
theorem offBG_exec
    (hk : KeyG P W M R E kc Bk K)
    (hℓ : ℓ ≤ 2) (c : Config) (hw : WordsBounded W c) (hctx : KCtx P W M R E c)
    (hroom : c.nreg ALLOC + K ≤ W)
    (ha : NormPos M P.sheared P.n (c.posR (rL R ℓ, rL R ℓ + 1)))
    (hb : NormPos M P.sheared P.n (c.posR (rL R ℓ + 2, rL R ℓ + 3)))
    (hae : c.nreg (rL R ℓ) < M.W.n) (hbe : c.nreg (rL R ℓ + 2) < M.W.n)
    (hbit : BitIs c (R + 100) (LexLt (c.nreg (rL R ℓ)) (ibv (c.nreg (rL R ℓ + 1)))
      (c.nreg (rL R ℓ + 2)) (ibv (c.nreg (rL R ℓ + 3))))) :
    runs P W (offBG kc R ℓ) c (K + 10) c',
      BitIs c' (R + 100) (M.key P.sheared (c.posR (rL R ℓ, rL R ℓ + 1)) <
        M.key P.sheared (c.posR (rL R ℓ + 2, rL R ℓ + 3))) ∧
      FrameB (BoffG R Bk) c c' := by
  set L := rL R ℓ with hL
  have hz := hctx.2.2.2.2.2.1
  have_hne_of
  have fr0 : FrameB (BoffG R Bk) c c := FrameB.refl _ _
  unfold offBG
  by_cases h1 : c.nreg L < c.nreg (L + 2)
  · exact ⟨c, _, .ifLtN_true h1 (.skip hw), by omega, by grind, fr0⟩
  by_cases h2 : c.nreg (L + 2) < c.nreg L
  · exact ⟨c, _, .ifLtN_false h1 (.ifLtN_true h2 (.skip hw)), by omega, by grind, fr0⟩
  by_cases h3 : c.nreg (R + 30) < c.nreg (L + 1)
  swap
  · exact ⟨c, _, .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_false h3 (.skip hw))), by omega,
      by grind, fr0⟩
  by_cases h4 : c.nreg (R + 30) < c.nreg (L + 3)
  swap
  · exact ⟨c, _, .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_true h3 (.ifLtN_false h4 (.skip hw)))),
      by omega, by grind, fr0⟩
  -- two interior positions of one edge: the key comparison
  obtain ⟨c₁, k₁, e₁, hk₁, b₁, f₁⟩ := auto hk L (L + 1) (L + 2) (L + 3) _
    _ _ _ c hw hctx ha.1 hae
    _ hb.1
  refine ⟨_, _, .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_true h3 (.ifLtN_true h4 (e₁ ;; Exec.copyN e₁.wb_right (R + 100) 50210)))), by omega, ⟨?_, ?_⟩, ?_⟩
  · simp only [upd_same]; exact b₁.1
  · simp only [upd_same]; exact b₁.2
  grind

/-! ## The cutting block -/

/-- **The cutting block of level `ℓ`** with the key comparison `kc`. -/
def cutBG (kc : ℕ → ℕ → ℕ → ℕ → Stmt) (R ℓ : ℕ) : Stmt :=
  kltSeq (R + 30) (cmpList R ℓ) ;; offBG kc R ℓ ;; formB R ;;
    selB (rL R ℓ) (R + 10 + 2 * ℓ) (R + 11 + 2 * ℓ) (R + 30) (rL R ℓ + 10) (rL R ℓ + 4)
      (rL R ℓ + 8) (R + 30 + ℓ) (R + 9) (R + 120) (R + 140) (R + 160) (R + 180) (R + 200)
      (R + 220)

/-- The registers written by `cutBG`. -/
def BcutG (R ℓ : ℕ) (Bk : ℕ → Bool) (r : ℕ) : Bool :=
  Bouts (cmpList R ℓ) r || BoffG R Bk r || Bform R r || decide (rL R ℓ + 4 ≤ r ∧ r < rL R ℓ + 14)

attribute [grind =] BcutG

theorem bouts_range (h : Bouts (cmpList R ℓ) r = true) : R + 100 ≤ r ∧ r < R + 108 := by
  simp only [Bouts, cmpOuts, cmpList, List.map_cons, List.map_nil, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  omega

/-- The cutting block writes scratch registers and registers of the key comparison. -/
theorem wrG_cut (hℓ : ℓ ≤ 2) (hBk : OpW Bk) : WrG R (BcutG R ℓ Bk) :=
  fun r hr => by
    simp only [BcutG, BoffG, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with ((h | h | h) | h) | h
    · have := bouts_range h; omega
    · omega
    · exact Or.inr (Or.inr (hBk r h))
    all_goals grind

/-- **The cutting block of level `ℓ`**: the pieces `levPieces` in the registers of the next
level (`rL R ℓ + 10 …`, `rL R ℓ + 4 …`, their number in `rL R ℓ + 8`). -/
theorem cutBG_exec (hR : RegsOK R) (hℓ : ℓ ≤ 2)
 (hBo : oracleBands ⊆ Bo) (hS : Stable Bo W R E)
    (hk : KeyG P W M R E kc Bk K) (hBk : OpW Bk) (c : Config) (hw : WordsBounded W c)
    (hW : 2 ≤ W) (hctx : KCtx P W M R E c) (hroom : c.nreg ALLOC + K ≤ W)
    (ha : NormPos M P.sheared P.n (c.posR (rL R ℓ, rL R ℓ + 1)))
    (hb : NormPos M P.sheared P.n (c.posR (rL R ℓ + 2, rL R ℓ + 3)))
    (hae : c.nreg (rL R ℓ) < M.W.n) (hbe : c.nreg (rL R ℓ + 2) < M.W.n) :
    runs P W (cutBG kc R ℓ) c (K + 500) c', PiecesAt c' (rL R ℓ + 10) (rL R ℓ + 4) (rL R ℓ + 8)
        (levPieces M P.sheared (c.nreg (R + 30 + ℓ) < c.nreg (R + 9))
          (c.posR (rL R ℓ, rL R ℓ + 1)) (c.posR (rL R ℓ + 2, rL R ℓ + 3))
          (c.nreg (R + 10 + 2 * ℓ)) (c.nreg (R + 11 + 2 * ℓ))) ∧
      FrameB (BcutG R ℓ Bk) c c' := by
  set L := rL R ℓ with hL
  have hLd : L = R + 40 + 10 * ℓ := rfl
  set Q := P.sheared
  set_a
  have hz := hctx.2.2.2.2.2.1
  have_hX
  have in₁ : agreesOn r c₁ c, (r < R + 100 ∨ R + 108 ≤ r) := fun r hr =>
    f₁.1 r (by
      cases hb : Bouts (cmpList R ℓ) r
      · rfl
      · have := bouts_range hb; omega)
  have_mem
  rw_hz
  have kxb : BitIs c₁ (R + 105) (M.key Q ⟨x, 0⟩ < M.key Q b) :=
    ⟨bxb.1, bxb.2.trans (vtx _ _ hX hb (Or.inl rfl))⟩
  have_gL0
  have_hA1
  have_pa
  obtain ⟨c₂, k₂, e₂, hk₂, kab, f₂⟩ := auto offBG_exec hk hℓ c₁ e₁.wb_right (KCtx.of_frameB hR hBo hS hctx e₁.wb_right f₁ fun r hr => by
      have := bouts_range hr; omega)
  rw [pa, pb] at kab
  have ks := fun {r : ℕ} {p : Prop} (h : BitIs c₁ r p) (hr : R + 100 < r ∧ r < R + 300) =>
    bitIs_keep h f₂ ((fun r hr => by
      simp only [BoffG, opW_R hBk hR (by omega) hr.2, Bool.or_false, beq_eq_false_iff_ne]
      omega) r hr)
  -- the six tests
  obtain ⟨c₃, k₃, e₃, hk₃, t1, t2, t3, t4, t5, t6, f₃⟩ := auto formB_exec (P := P) R c₂ e₂.wb_right
    hW kab (auto ks ⟨bax.1, bax.2.trans (vtx _ _ ha hX (Or.inr rfl))⟩) _ (auto ks ⟨bay.1, bay.2.trans (vtx _ _ ha hY (Or.inr rfl))⟩)
  -- registers of `c` read by the selection
  have gR : ∀ i, i < 100 → c₃.nreg (R + i) = c.nreg (R + i) := fun i hi => by
    rw [auto f₃.1 (R + i),
      f₂.1 (R + i) (by
        simp only [BoffG, opW_R hBk hR (r := R + i) (by omega) (by omega), Bool.or_false,
          beq_eq_false_iff_ne]; omega), auto in₁ (R + i)]
  have_gR
  · -- the pieces
    rw_selPos
    have hp3 : (c₃.nreg (R + 30 + ℓ) < c₃.nreg (R + 9)) ↔
        (c.nreg (R + 30 + ℓ) < c.nreg (R + 9)) := by
      rwd [gR', gR']
    unfold levPieces
    by_cases hp : c.nreg (R + 30 + ℓ) < c.nreg (R + 9)
    · rw_nreg
      omega
    · rw_nreg_2
  · -- the frame
    have_f₄
