module

public import Chazelle.Auto
public import Chazelle.Core.RestoreTKey
public import Chazelle.Core.RestoreDrvProg

/-!
# WP-E, the candidate test on the RAM, part 3: the run invariant

A run of the candidate test starts in a configuration `c₀` satisfying the precondition of
`TestOK`; its fixed data (the model `M` of the descriptor, a chain model or the interior model,
the normal form `N`, …) are collected in `TGood`.  Every intermediate configuration `c`
satisfies `TInv`: the inputs (band `bRestore` below `83010`) are unchanged; the constants are in
place (`83020`: the chain descriptor address `MD + 1`, `83021`: the model header, `83022`: `0`,
`83023`: `1`); the allocator has not decreased and the memory below the initial allocator is
unchanged.

* `chainDesc_agree`, `chainWF_agree`: a chain descriptor survives changes of the memory at or
  above its bound.
* `TInv.modelDesc`, `TInv.chain`, `TInv.nfAt`: the descriptors stay readable.
* `TInv.prim`: a primitive call (a `Frame primBands` step) is a step of the run (`TStep`).
* `TInv.regs`: a register step inside band `bRestore` from `83010` on, off the constants,
  keeps `TInv`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim

/-! ## Descriptors survive changes above their bound -/

variable {m m' : ℕ → ℕ} {B E bw E' k : ℕ} {H : Host} {C : Chain} {c' : Config}

theorem hostAt_agree_r (h : HostAt m B H)
    (hE : B + 3 * H.length + 4 ≤ E) (hm : sameBelow E m' m) : HostAt m' B H := by
  grind [HostAt]

theorem chainDesc_agree {Q : Polygon}
    (hC : ChainDescAt m bw Q H C) (hb : bw + 5 ≤ E) (hE : m bw + 3 * H.length + 4 ≤ E)
    (he : sameBelow E m' m) : ChainDescAt m' bw Q H C := by
  obtain ⟨h0, h1, h2⟩ := hC
  refine ⟨?_, h1, by grind⟩
  grind [hostAt_agree_r]

theorem chainWF_agree {P : Polygon}
    (hwf : ChainWF P E m bw) (hC : ChainDescAt m bw P.sheared H C)
    (he : sameBelow E m' m) (hEE : E ≤ E') : ChainWF P E' m' bw := by
  obtain ⟨hl, hHW, hEb, hs⟩ := hwf.2 H C hC
  have hb := hwf.1
  refine ⟨by omega, fun H' C' hC' => ?_⟩
  have c0 : m' bw = m bw := by grind
  have hHH := NFLoc.hostAt_unique (by rw [← c0]; exact hC'.1) (hostAt_agree_r hC.1 hEb he)
  subst hHH
  refine ⟨hl, hHW, by omega, ?_⟩
  have e1 : C'.s = C.s := by rwd [← hC'.2.2.1, ← hC.2.2.1, he]
  have e2 : C'.P = C.P := by rw [hC'.2.1, hC.2.1]
  grind

/-! ## The fixed data of a run -/

/-- **The fixed data of a run of the candidate test** from `c₀` (model `M`, normal form `N`). -/
structure TGood (P : Polygon) (W : ℕ) (M : Model) (N : NF) (c₀ : Config) : Prop where
  hG : P.GoodEnv
  hW : hostWords P.n ≤ W
  hMD : ModelDescAt c₀.nmem (c₀.nreg 83000) P.sheared M
  hwfMD : ModelDescWF P (c₀.nreg ALLOC) c₀.nmem (c₀.nreg 83000)
  hreg : c₀.nmem (c₀.nreg 83000) = 0 → ∀ H C, ChainDescAt c₀.nmem (c₀.nreg 83000 + 1) P.sheared H C →
    HostRegular P.sheared.n H
  hsimp : c₀.nmem (c₀.nreg 83000) = 0 → ∀ H C,
    ChainDescAt c₀.nmem (c₀.nreg 83000 + 1) P.sheared H C → C.P.Simple
  hkind : OkModel P M ∨ M = P.sheared.interiorModel
  hGM : M.GoodModel
  hWm : ∀ C : Chain, M = C.model → 2 * C.m + 7 ≤ W
  hN : NFWithin c₀.nmem (c₀.nreg 83001) (c₀.nreg ALLOC) N
  hNF : M.IsNF P.sheared N
  hr : c₀.nreg 83002 < N.nRegions
  hxe : c₀.nreg 83005 < M.W.n
  hxp : M.ProperPos P.sheared P.n ⟨c₀.nreg 83005, c₀.nreg 83006⟩
  hxc : c₀.nreg 83006 = 0 ∨ 0 < M.param P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩
  hxC : ∀ C : Chain, M = C.model → M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩ ∈ C.set
  hh : c₀.nreg 83007 < P.n
  hy : (P.sheared.vtx (c₀.nreg 83007)).2 = (M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩).2
  hσ : c₀.nreg 83008 ≤ 1

/-- **The run invariant** relative to the start `c₀`. -/
structure TInv (W : ℕ) (c₀ c : Config) : Prop where
  hw : WordsBounded W c
  hin : ∀ q, 80000 ≤ q → q < 83010 → c.nreg q = c₀.nreg q
  hA : c₀.nreg ALLOC ≤ c.nreg ALLOC
  hm : ∀ a, a < c₀.nreg ALLOC → c.nmem a = c₀.nmem a
  h20 : c.nreg 83020 = c₀.nreg 83000 + 1
  h21 : c.nreg 83021 = c₀.nmem (c₀.nreg 83000)
  h22 : c.nreg 83022 = 0
  h23 : c.nreg 83023 = 1

/-- **One step of a run**: the invariant after it, the relative frame, band `bRestore`
unchanged. -/
def TStep (W : ℕ) (c₀ c c' : Config) (k : ℕ) : Prop :=
  TInv W c₀ c' ∧ RF dBands (c₀.nreg ALLOC) c c' k ∧
    ∀ q, 80000 ≤ q → q < 90000 → c'.nreg q = c.nreg q

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

section
variable (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
include hE hI

/-- The model descriptor, at any configuration of the run. -/
theorem TInv.modelDesc :
    ModelDescAt c.nmem (c.nreg 83000) P.sheared M ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg 83000) := by
  have h0 := auto hI.hin 83000
  have hA6 := hE.hwfMD.1
  rcases hE.hMD with ⟨hz, H, C, hC, hM⟩ | ⟨h1⟩
  · have hcw := hE.hwfMD.2 hz
    obtain ⟨-, -, hEb, -⟩ := hcw.2 H C hC
    have hC' := chainDesc_agree hC hcw.1 hEb hI.hm
    grind [ModelDescAt, hA, hm, chainWF_agree, ModelDescWF]
  · have h1' : c.nmem (c₀.nreg 83000) = 1 := by grind [hm]
    have hb' : c.nmem (c₀.nreg 83000 + 1) = c₀.nmem (c₀.nreg 83000 + 1) := auto hI.hm
    rw [h0]
    exact ⟨auto Or.inr, by have := hI.hA; omega,
      by omega⟩

/-- **The chain descriptor of a chain model**, at any configuration of the run. -/
theorem TInv.chain
    (hM : M = C.model) :
    ∃ H C', ChainDescAt c.nmem (c.nreg 83020) P.sheared H C' ∧ M = C'.model ∧
      ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 83020) := by
  obtain ⟨hMD, hwf⟩ := hI.modelDesc hE
  obtain ⟨hz, H, C', hC, hM'⟩ := chainDesc_of hMD hM
  rwd [hI.h20, ← hI.hin]
  exact ⟨H, C', hC, hM', hwf.2 hz⟩

theorem TInv.nfWithin :
    NFWithin c.nmem (c.nreg 83001) (c₀.nreg ALLOC) N := by
  rwd [hI.hin]
  exact hE.hN.transport hI.hm

end

/-- The primitive bands are bands of the test. -/
theorem primBands_sub : primBands ⊆ dBands := by decide

/-- **A primitive step keeps the invariant** and band `bRestore`. -/
theorem TInv.prim (hI : TInv W c₀ c) (hw : WordsBounded W c')
    (hf : Frame primBands c c' k) : TStep W c₀ c c' k := by
  have h8 : agreesOn q c' c, 80000 ≤ q → q < 90000 := by grind
  refine ⟨⟨hw, fun q h1 h2 => (auto h8 q).trans (hI.hin q h1 h2),
    hI.hA.trans hf.2.2.2.2.2.1, fun a ha => (hf.2.2.1 a (by have := hI.hA; omega)).trans
      (hI.hm a ha), by grind [h20],
    by grind [h21],
    by grind [h22],
    by grind [h23]⟩,
    (RF.of_frame hf hI.hA).mono primBands_sub le_rfl, h8⟩

theorem TStep.trans {c₁ c₂ : Config} {k₁ k₂ : ℕ} (h₁ : TStep W c₀ c c₁ k₁)
    (h₂ : TStep W c₀ c₁ c₂ k₂) : TStep W c₀ c c₂ (k₁ + k₂) :=
  ⟨h₂.1, h₁.2.1.trans h₂.2.1, fun q h1 h2 => (h₂.2.2 q h1 h2).trans (h₁.2.2 q h1 h2)⟩

theorem TStep.mono {c' : Config} {k k' : ℕ} (h : TStep W c₀ c c' k) (hk : k ≤ k') :
    TStep W c₀ c c' k' :=
  ⟨h.1, h.2.1.mono subset_rfl hk, h.2.2⟩

section
variable (hI : TInv W c₀ c) (hw : WordsBounded W c')
include hI hw

/-- **A step writing only registers of the primitive bands.** -/
theorem TInv.stepB {B : ℕ → Bool}
    (hf : SignK.FrameB B c c') (hB : ∀ r, B r = true → bandOf r ∈ primBands ∧ r ≠ ALLOC)
    (k : ℕ) : TStep W c₀ c c' k :=
  hI.prim hw (NFLoc.frame_of_frameB hf hB k)

/-- **A register step inside band `bRestore` from `83010` on keeps the invariant.** -/
theorem TInv.regs
    (hr : agreesOn r c' c, (r < 83010 ∨ 90000 ≤ r ∨ (83020 ≤ r ∧ r < 83024)))
    (hrr : c'.rreg = c.rreg) (hm : c'.nmem = c.nmem) (hrm : c'.rmem = c.rmem)
    (ho : c'.output = c.output) : TInv W c₀ c' ∧ RF dBands (c₀.nreg ALLOC) c c' k := by
  refine ⟨⟨hw, fun q h1 h2 => (auto hr q).trans (hI.hin q h1 h2), by rw [show c'.nreg ALLOC = c.nreg ALLOC by grind]; exact hI.hA,
    fun a ha => by rw [hm]; exact hI.hm a ha, by grind [h20],
    by grind [h21], by grind [h22],
    by grind [h23]⟩,
    auto rf_of_regs⟩
