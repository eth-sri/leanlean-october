module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepPhB

/-!
# Lemma 3.6 (WP-H), preprocessing part 30: descriptors and tables in memory

Memory facts of the preprocessing that survive changes above a bound: chain descriptors and their
copies (the model descriptor), the well-formedness of a copied descriptor, the locator facts of the
zipper (`zloc`), the region table of the star chords (`rgMem_of`), and addresses of robust layouts.
-/

namespace Chazelle.Core.OracleR

@[expose] public section

variable {E v B D X D' MD W NB TB L A₀ : ℕ} {m m' m₀ : ℕ → ℕ} {H : Host} {Q P : Polygon}
  {C : Chain} {N : NF}

/-- A word reached through a robustly determined address lies below the bound. -/
theorem robust_addrF {f : (ℕ → ℕ) → ℕ}
    (hf : ∀ m', (sameBelow E m' m) → f m' = f m)
    (h : Robust E m fun m' => m' (f m') = v) : f m < E := by
  by_contra hge
  have := h _ (show ∀ a, a < E → Function.update m (f m) (v + 1) a = m a by grind)
  grind

/-- A host layout depends only on the memory below its end. -/
theorem hostAt_agree (h : HostAt m B H)
    (hE : B + 3 * H.length + 4 ≤ E) (hm : sameBelow E m' m) : HostAt m' B H := by
  grind [HostAt]

section
variable (h : ChainDescAt m D Q H C)
include h

/-- A chain descriptor depends only on the memory below its end. -/
theorem chainDescAt_agree
    (hD : D + 5 ≤ X) (hH : m D + 3 * H.length + 4 ≤ X)
    (hm : sameBelow X m' m) : ChainDescAt m' D Q H C := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, h1, by grind⟩
  grind [hostAt_agree]

/-- A copy of a chain descriptor describes the same chain. -/
theorem chainDescAt_copy
    (hc : ∀ i, i < 5 → m (D' + i) = m (D + i)) :
    ChainDescAt m D' Q H C := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have e0 := auto hc 0; have e4 := auto hc 4
  exact ⟨by grind, h1, by rwa [auto hc 1], by rwa [auto hc 2], by rwa [auto hc 3],
    by grind⟩

end

/-- A well-formed chain descriptor stays well formed under a change above the bound. -/
theorem chainWF_agree
    (hwf : ChainWF P X m D) (hD : ChainDescAt m D P.sheared H C)
    (hm : sameBelow X m' m) : ChainWF P X m' D := by
  obtain ⟨hDX, hall⟩ := hwf
  obtain ⟨h1, h2, h3, h4⟩ := hall H C hD
  refine ⟨hDX, fun H' C' hC' => ?_⟩
  have hH := NFLoc.hostAt_unique hC'.1 (chainDescAt_agree hD hDX h3 hm).1
  grind [ChainDescAt]

/-- **The model descriptor** made of `0` and a copy of a well-formed chain descriptor. -/
theorem modelDesc_of
    (hD : ChainDescAt m D P.sheared H C) (hwf : ChainWF P X m D) (h0 : m MD = 0)
    (hc : ∀ i, i < 5 → m (MD + 1 + i) = m (D + i)) (hMX : MD + 6 ≤ X) :
    ModelDescAt m MD P.sheared C.model ∧ ModelDescWF P X m MD := by
  have hD' := chainDescAt_copy hD hc
  refine ⟨auto Or.inl, hMX, fun _ => ⟨by omega, fun H' C' hC' => ?_⟩⟩
  have hH := NFLoc.hostAt_unique hC'.1 hD'.1
  have hC := NFLoc.chain_eq_of_desc hC' hD'
  subst hH hC
  have e0 : m (MD + 1) = m D := by have := auto hc 0; omega
  obtain ⟨h1⟩ := hwf.2 H' C' hD
  grind

/-- The region table of the star chords from the normal form. -/
theorem rgMem_of {M : Model} (hNF : NFAt m B N)
    (hN : M.IsNF Q N) :
    RgMem m (m (B + 4)) (m (B + 6)) N.arcs.length (fun p => N.seq.getD p 0)
      (fun j => (N.arc j).reg) :=
  ⟨fun p hp => hNF.2.2.2.2.2.2.2.2.1 p (by rw [NFLoc.seq_length hN]; omega),
    fun p hp => NFLoc.seq_lt hN hp, fun j hj => (hNF.2.2.2.2.2.2.1 j hj).1⟩

/-- **The locator facts of the zipper** from the descriptors and tables of phase A. -/
theorem zloc_of
    {V : QV} (hHW : hostWords P.n ≤ W) (hsimp : C.P.Simple)
    (hD : ChainDescAt m₀ D P.sheared H C) (hwf : ChainWF P A₀ m₀ D)
    (hNFw : NFWithin m₀ NB A₀ N) (hN : C.model.IsNF P.sheared N)
    (hagree : sameBelow A₀ m m₀) (hmd0 : m MD = 0)
    (hmdc : ∀ i, i < 5 → m (MD + 1 + i) = m₀ (D + i)) (hA₀MD : A₀ ≤ MD) (hMD6 : MD + 6 ≤ TB)
    (htab : ∀ j, j < L → m (TB + j) = 2 ^ j) (hAlt : N.arcs.length < 2 ^ L)
    (hTBX : TB + L ≤ X) (hXW : X ≤ W)
    (hVMD : V.MD = MD) (hVNB : V.NB = NB) (hVTB : V.TB = TB) (hVL : V.L = L)
    (hVA : V.A = N.arcs.length) (hVAB : V.AB = m₀ (NB + 4)) (hVSB : V.SB = m₀ (NB + 6))
    (hVμ : N.arcs.length ≤ V.μ) :
    Robust X m fun m' => LocMemOK P V m' W C.model N ∧ m' (V.NB + 4) = V.AB ∧
      m' (V.NB + 6) = V.SB := by
  intro m' hm'
  have_hQn
  obtain ⟨hNB7⟩ := NFLoc.nfWithin_bounds hNFw hN (OracleR.arcs_pos hsimp hN)
  have hNF' : NFAt m' NB N := auto hNFw m'
  obtain ⟨hDA, hall⟩ := hwf
  obtain ⟨h1, h2, h3, h4⟩ := hall H C hD
  have hwf' : ChainWF P X m' D :=
    auto ChainWF.mono (auto chainWF_agree ⟨hDA, hall⟩)
  obtain ⟨hmd, hmdwf⟩ := auto modelDesc_of (MD := MD) (auto chainDescAt_agree) hwf'
  obtain ⟨hMDW⟩ := auto NFLoc.locChainWF_of
  have e4 : m' (NB + 4) = m₀ (NB + 4) := by grind
  have e6 : m' (NB + 6) = m₀ (NB + 6) := by grind
  refine ⟨⟨by grind, auto Or.inl, by omega,
    by grind, by grind, hN, hVA, fun j hj => ?_,
    by grind,
    by grind, by omega,
    by grind, by grind,
    by omega, by omega⟩, by grind⟩
  obtain ⟨-, -, -, reg, -, -, -, -, -, -, hpp⟩ := hN
  grind
