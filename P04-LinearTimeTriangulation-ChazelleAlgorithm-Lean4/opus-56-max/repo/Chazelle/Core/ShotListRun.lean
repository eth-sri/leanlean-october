module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListLeaf

/-!
# Shooting at a list of arcs with holes, part 6: the shooting context and the leaf

`ShotCtx`: the facts every shot of the wrapper needs (the context `X` in memory with room for the
weight bound, the model descriptor of the chain model at `R`, the chain descriptor at `R + 34`,
the constants).  It survives the frames of the wrapper's steps (`ShotCtx.frame`, using
`X.CapLocal`).  `leaf_exec`: one shot at the piece of level `3` with the shooter `sh`.
-/

namespace Chazelle.Core.ShotList

open Machine Programs SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## Descriptors survive memory changes above the allocator -/

variable {P : Polygon} {m m' F : ℕ → ℕ} {D E E' W R k i r : ℕ} {H : Host} {C : Chain} {X : MemCtx}
  {Ok : Polygon → Model → Prop} {c c' : Config}

/-- A well-formed model descriptor of a chain model below `E` survives a change of the memory at
or above `E` (and a larger bound). -/
theorem modelDesc_keep
    (hwf : ModelDescWF P E m D) (h0 : m D = 0) (hC : ChainDescAt m (D + 1) P.sheared H C)
    (he : sameBelow E m' m) (hE : E ≤ E') :
    ModelDescWF P E' m' D ∧ m' D = 0 ∧ ChainDescAt m' (D + 1) P.sheared H C := by
  obtain ⟨hD6, hch⟩ := hwf
  have hcw := hch h0
  obtain ⟨-, -, hEb, -⟩ := hcw.2 H C hC
  refine ⟨⟨by omega, fun _ => auto chainWF_copy⟩, by grind, auto chainDescAt_copy⟩

/-! ## The shooting context -/

/-- **The shooting context** at `R`: the facts the shots need, for the chain `C` on the host `H`. -/
def ShotCtx (P : Polygon) (W : ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop) (R : ℕ)
    (c : Config) (H : Host) (C : Chain) : Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧
    X.holds P c.nmem (c.nreg (R + 8)) (c.nreg ALLOC) ∧
    c.nreg (R + 7) ≤ X.cap P c.nmem (c.nreg (R + 8)) ∧
    ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg R) ∧ c.nmem (c.nreg R) = 0 ∧
    ChainDescAt c.nmem (c.nreg R + 1) P.sheared H C ∧ c.nreg (R + 34) = c.nreg R + 1 ∧
    (∀ H', HostAt c.nmem (c.nmem (c.nreg R + 1)) H' → HostRegular P.n H') ∧
    Ok P C.model ∧ 2 * C.m + 7 ≤ W ∧ c.nreg (R + 30) = 0 ∧ c.nreg (R + 31) = 1 ∧
    BitIs c (R + 35) (c.nreg (R + 6) = 1)

section
variable (h : ShotCtx P W X Ok R c H C)
include h

theorem ShotCtx.modelDesc :
    ModelDescAt c.nmem (c.nreg R) P.sheared C.model :=
  Or.inl ⟨h.2.2.2.2.2.1, H, C, h.2.2.2.2.2.2.1, rfl⟩

theorem ShotCtx.chainWF :
    ChainWF P (c.nreg ALLOC) c.nmem (c.nreg (R + 34)) := by
  rw [h.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.1.2 h.2.2.2.2.2.1

end

/-- **The shooting context survives** a frame of the oracle bands that keeps the registers
`R … R + 8` and `R + 30 … R + 35`. -/
theorem ShotCtx.frame
    (hXl : X.CapLocal) {Wr : ℕ → Prop}
    (h : ShotCtx P W X Ok R c H C) (hf : FrameR oracleBands Wr c c' k)
    (hr : ∀ i, (i ≤ 8 ∨ (30 ≤ i ∧ i ≤ 35)) → c'.nreg (R + i) = c.nreg (R + i)) :
    ShotCtx P W X Ok R c' H C := by
  obtain ⟨hG, hHW, hX, hcap, hmwf, h0, hC, h34, hreg, hOk, hm, h30, h31, hσ⟩ := h
  obtain ⟨-, -, hmem, -, -, hA, -⟩ := hf
  have he := hmem
  have r0 : c'.nreg R = c.nreg R := by simpa using auto hr 0
  obtain ⟨mw', h0', hC'⟩ := auto modelDesc_keep
  obtain ⟨-, -, hEb, -⟩ := (hmwf.2 h0).2 H C hC
  refine ⟨hG, hHW, ?_, ?_, by grind, by grind, by rwa [r0],
    by grind, ?_, hOk, hm, by grind,
    by grind, ⟨by rwd [hr]; exact hσ.1,
      by rwd [hr, hr]; exact hσ.2⟩⟩
  · rwd [hr]
    exact X.mono P _ _ _ _ hA (auto X.local_ P _ _ _ _ _ hX)
  · rw [auto hr 8, auto hr 7, auto hXl P c.nmem c'.nmem]; omega
  · intro H' hH'
    rw [r0, he _ (by
        have := hmwf.1; omega)] at hH'
    have hH := hostAt_agree hC.1 hEb he
    grind [HostAt]


/-! ## Bands -/

theorem rd_shoot (c : Config) (i : ℕ) : rd c bShoot i = c.nreg (140000 + i) := by
  simp [rd, bandReg, bShoot]

/-- The caller's registers are outside the oracle bands. -/
theorem band_R (hR : RegsOK R) (hi : i < 300) : bandOf (R + i) ∉ oracleBands := by
  simp only [oracleBands, kernelBands, bSign, bSort, bBuild, bLocate, bDecomp, bOQuery, bShoot,
    bCut, bCluster, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, bandOf]
  grind

theorem band_prim (h : Bprim r = true) : bandOf r ∈ oracleBands := by
  grind

theorem band_locate (h : 50000 ≤ r ∧ r < 60000) : bandOf r ∈ oracleBands := by
  grind

theorem band_shoot (h : 140000 ≤ r ∧ r < 150000) : bandOf r ∈ oracleBands := by
  grind

/-! ## The leaf with the shooter -/

/-- The registers of the caller's block written by a leaf. -/
def WrLeaf (R : ℕ) (r : ℕ) : Prop := (R + 20 ≤ r ∧ r < R + 28) ∨ (R + 240 ≤ r ∧ r < R + 250)

attribute [grind =] WrLeaf

/-- **One shot at the piece of level `3`**: the running minimum extends to the piece. -/
theorem leaf_exec {sh : Stmt} {Bs : Finset ℕ}
 (hsh : ShooterOKE sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) (hR : RegsOK R) (c : Config)
    (hw : WordsBounded W c) (hctx : ShotCtx P W X Ok R c H C)
    (hp1 : C.model.ProperPos P.sheared P.n (c.pieceR (R + 70)).1)
    (hp2 : C.model.ProperPos P.sheared P.n (c.pieceR (R + 70)).2)
    (he1 : (c.pieceR (R + 70)).1.edge < C.model.W.n)
    (he2 : (c.pieceR (R + 70)).2.edge < C.model.W.n)
    (hi1 : (c.pieceR (R + 70)).1.hgt = 0 ∨
      C.model.InnerPt (C.model.pos P.sheared (c.pieceR (R + 70)).1))
    (hi2 : (c.pieceR (R + 70)).2.hgt = 0 ∨
      C.model.InnerPt (C.model.pos P.sheared (c.pieceR (R + 70)).2))
    (hwt : C.model.arcWt (C.model.key P.sheared (c.pieceR (R + 70)).1)
      (C.model.key P.sheared (c.pieceR (R + 70)).2) ≤ c.nreg (R + 7))
    {o : Origin} (ho : c.OriginIn (R + 3) o) (hol : o.Lt P.n C.model)
    (hof : (∃ q, o = .walk ⟨q, 0⟩) ∨ (C.model.InnerPt (o.eval C.model P.sheared) ∧
      ∀ x, o = .walk x → C.model.ProperPos P.sheared P.n x))
    (hon : o.eval C.model P.sheared ∉ C.model.arcSet
      (C.model.key P.sheared (c.pieceR (R + 70)).1)
      (C.model.key P.sheared (c.pieceR (R + 70)).2))
    (hoy : |(o.eval C.model P.sheared).2| < C.radius) {S : Set Point}
    (hbest : BestOK P C R c S (o.eval C.model P.sheared) (dirOf (c.nreg (R + 6))))
    (hroom : c.nreg ALLOC + F (c.nreg (R + 7)) + 17500 ≤ W) :
    ∃ c' k, Exec P W (leaf sh R) c c' k ∧ k ≤ F (c.nreg (R + 7)) + 17500 ∧
      BestOK P C R c' (S ∪ C.model.arcSet
        (C.model.key P.sheared (c.pieceR (R + 70)).1)
        (C.model.key P.sheared (c.pieceR (R + 70)).2))
        (o.eval C.model P.sheared) (dirOf (c.nreg (R + 6))) ∧
      FrameR oracleBands (WrLeaf R) c c' k := by
  have h := hR; unfold RegsOK at h
  set M := C.model with hM
  set Q := P.sheared
  set_z_2
  set_A_4
  -- the shooter's inputs
  obtain_c₁_3
  have hM1 := f₁.2.2.1
  have hMD := hctx.modelDesc
  obtain ⟨hG, hHW, hX, hcap, hmwf, h0, hC, h34, hreg, hOk, hm, h30, h31, hσb⟩ := hctx
  have_hO1
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, fr₂⟩ := hsh P W c₁ e₁.wb_right
    ⟨hG, hHW, by grind [rd_shoot],
      by grind [rd_shoot],
      by grind [rd_shoot],
      fun _ H' C' hC' => by
        rw [rd_shoot, s0, hM1] at hC'
        rw [show P.sheared.n = P.n from shear_n _ _]; exact hreg H' hC'.1, M,
      by grind [rd_shoot], hOk,
      by rwa [rd_shoot, rd_shoot, s1, s2], by rwa [rd_shoot, rd_shoot, s3, s4],
      by rwa [rd_shoot, s1], by rwa [rd_shoot, s3],
      by rwa [rd_shoot, rd_shoot, s1, s2], by rwa [rd_shoot, rd_shoot, s3, s4],
      by rwa [rd_shoot, rd_shoot, rd_shoot, rd_shoot, rd_shoot, s1, s2, s3, s4, s9],
      o, hol, hO1, hof, by rwa [rd_shoot, rd_shoot, rd_shoot, rd_shoot, s1, s2, s3, s4]⟩
    (by grind [rd_shoot])
  replace hk₂ : k₂ ≤ F (c.nreg (R + 7)) := by
    grind [rd_shoot]
  have post := post₂ M o (by grind [rd_shoot]) hO1
  simp only [rd_shoot, Nat.reduceAdd, s1, s2, s3, s4, s8] at post
  obtain ⟨hhit, hnoh⟩ := post
  -- registers of the caller's block survive the shot
  have hR2 : ∀ i, i < 300 → c₂.nreg (R + i) = c.nreg (R + i) := fun i hi => by
    rw [auto fr₂.1 _ fun hb => band_R hR hi (hBs hb), (show ∀ i, i < 300 → c₁.nreg (R + i) = c.nreg (R + i) by grind) i hi]
  have F01 : FrameR oracleBands (WrLeaf R) c c₁ k₁ := FrameR.of_frameB f₁ (fun r hr => by
    right; simp [setList] at hr; exact auto band_shoot) (by simp [setList, ALLOC]) _
  have F02 := F01.trans ((FrameR.of_frame fr₂).mono hBs (fun _ h => h) le_rfl)
  have ctx₂ :=
    ShotCtx.frame hXl ⟨hG, hHW, hX, hcap, hmwf, h0, hC, h34, hreg, hOk, hm, h30, h31, hσb⟩ F02
      fun i hi => auto hR2 i
  have best₂ := hbest.congr (auto hR2 20) (auto hR2 21)
    (auto hR2 22) (auto hR2 24) (auto hR2 25) (auto hR2 26)
    (auto hR2 27)
  have c31 : c₂.nreg (R + 31) = 1 := by grind
  have nohit : c₂.nreg 140010 ≠ 1 → BestOK P C R c₂ (S ∪ A) z σ := fun hne => by
    refine_1
  by_cases g1 : c₂.nreg (R + 31) < c₂.nreg 140010
  · refine ⟨c₂, _, e₁ ;; e₂ ;; .ifLtN_true g1 (.skip e₂.wb_right), by omega,
      by grind, ?_⟩
    grind [FrameR]
  by_cases g2 : c₂.nreg 140010 < c₂.nreg (R + 31)
  · refine ⟨c₂, _, e₁ ;; e₂ ;; .ifLtN_false g1 (.ifLtN_true g2 (.skip e₂.wb_right)), by omega,
      by grind, ?_⟩
    grind [FrameR]
  -- a hit
  obtain ⟨t, htA, hpp, hpe, hpos⟩ := auto hhit
  obtain ⟨-, hHW2, -, -, hmwf2, h02, hC2, h342, hreg2, -, -, h302, h312, hσb2⟩ := ctx₂
  obtain ⟨c₃, k₃, e₃, hk₃, best₃, f₃⟩ := auto leafHit_exec hR c₂ e₂.wb_right hG hHW2 (by rw [h342]; exact hmwf2.2 h02) (by rwa [h342])
  refine ⟨c₃, _, e₁ ;; e₂ ;; .ifLtN_false g1 (.ifLtN_false g2 e₃), by omega, best₃, ?_⟩
  have F23 : FrameR oracleBands (WrLeaf R) c₂ c₃ k₃ := FrameR.of_frameB f₃ ((by grind [band_locate, band_prim]))
    (by unfold ALLOC; simp only [Bhit, Bprim, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega) _
  exact auto (F02.trans F23).mono
