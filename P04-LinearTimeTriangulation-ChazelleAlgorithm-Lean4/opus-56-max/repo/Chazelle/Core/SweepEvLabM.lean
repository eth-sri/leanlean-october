module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvCand3
public import Chazelle.Core.SweepMachine17
public import Chazelle.Core.SweepMachine9

/-!
# The sweep (WP-D), stage 3: the labels of a found chord (mathematics)

`evSideLab_fused`: the chord of `C` seen from a valid origin `a` (an end of the chord `k` of `N₂`,
on `C₂`, not the shared vertex, not the top of `C₂`) along the chord has the side labels
`{up k, dn k}` (`EvSideLab`), by `sideLabel_sub`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Visibility (rayPt)
namespace Sweep

variable {Q : Polygon} {N : NF} {k : ℕ}

variable {J : Merge.Junction}

/-- **The regions above and below a chord record** are on its sides. -/
theorem sideOf_rec {M : Model} (hN : M.IsNF Q N)
    (hk : k < N.nChords) :
    M.SideOf 1 ((N.chord k).toSet M Q) (regOf M Q N (N.chord k).up) ∧
      M.SideOf (-1) ((N.chord k).toSet M Q) (regOf M Q N (N.chord k).dn) := by
  obtain ⟨-, hsides, -⟩ := regOf_spec hN
  obtain ⟨-, -, h⟩ := hsides k hk
  refine ⟨fun z hz hzD => ?_, fun z hz hzD => ?_⟩
  · obtain ⟨ε₀, hε₀, hε⟩ := h z hz hzD
    filter_upwards [Ioo_mem_nhdsGT hε₀] with δ hδ
    grind
  · obtain ⟨ε₀, hε₀, hε⟩ := h z hz hzD
    filter_upwards [Ioo_mem_nhdsGT hε₀] with δ hδ
    grind

/-- **The side labels of a found chord.** -/
theorem evSideLab_fused (hP : J.P.Simple)
    (hN : J.right.model.IsNF Q N)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus (N.F J.right.model Q)))
 (hk : k < N.nChords) {a : Point} {σ : ℝ}
    (ha : (σ = 1 ∧ a = Merge.lend ((N.chord k).toSet J.right.model Q)) ∨
      (σ = -1 ∧ a = Merge.rend ((N.chord k).toSet J.right.model Q)))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared) (hat : a ≠ J.right.top)
    (hfree : J.whole.FreeAt a σ) :
    EvSideLab J (N.F J.right.model Q)
      (labSet J Q N 2 (N.chord k).up (N.chord k).dn 0 0) (J.whole.shoot a σ) := by
  set S₂ := N.F J.right.model Q with hS₂d
  set ch := (N.chord k).toSet J.right.model Q with hch
  have hS₂ : J.right.model.ChordFamily Q S₂ := hN.1
  have hchm : ch ∈ S₂ := by
    refine_chord
    grind
  have hf := auto shoot_end_mem
  obtain ⟨pB, tB, hB, hpt⟩ := endpoint_attach (FactsChain.walkAx J.whole hP) (F₂plus_subset J hS₂.2.1 hf) (origin_mem J) fun hd =>
      J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset haR)
  have hoff := auto off_right_pt J hP hS₂.2.1 hS₂.1 hB.1 hB.2.1 hB.2.2.1
  obtain ⟨hup, hdn⟩ := sideOf_rec hN hk
  obtain ⟨hreg, -⟩ := regOf_spec hN
  obtain ⟨hup', hdn', -⟩ := (regOf_spec hN).2.1 k hk
  intro G hG ρ hρ hS
  rcases hρ with rfl | rfl
  · refine ⟨regOf J.right.model Q N (N.chord k).up, Or.inl ⟨(N.chord k).up,
      by grind, rfl⟩, hreg.1 _ hup', ?_⟩
    exact auto sideLabel_sub J hP hS₂ hF hchm hf (shoot_sub_end hS₂.2.1 hchm ha) hB hoff.1 hoff.2 _ (Or.inl rfl) (hreg.1 _ hup')
      hup G
  · refine ⟨regOf J.right.model Q N (N.chord k).dn, Or.inl ⟨(N.chord k).dn,
      by grind, rfl⟩, hreg.1 _ hdn', ?_⟩
    exact auto sideLabel_sub J hP hS₂ hF hchm hf (shoot_sub_end hS₂.2.1 hchm ha) hB hoff.1 hoff.2 _ (Or.inr rfl) (hreg.1 _ hdn')
      hdn G
