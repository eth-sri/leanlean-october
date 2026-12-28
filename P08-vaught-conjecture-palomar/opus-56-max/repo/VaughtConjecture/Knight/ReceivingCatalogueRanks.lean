/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorLowHighNormalization
public import VaughtConjecture.Knight.RowFactorization
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.CanonicalPairedInverse
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.OrbitPrefixSupport
public import VaughtConjecture.Knight.LadderScalarRendering
public import VaughtConjecture.Knight.SourcePrefixRows
public import VaughtConjecture.Knight.AmbientGradeCharts

/-! # Rank preservation for downward catalogue normalization

The finite rank table depends on order, equality and bottom, not the numerical
choice of codes. A monotone encoder with a monotone left inverse on the tracked
field values preserves every field rank. Paired-slot normalization has such a
decoder for proper profiles, including profiles invisible at the lower grade.

Consequently each existing grade-two controller has an actual grade-one
catalogue image with identical ranks and identical lower ladder readings.
There is no converse: a newly repaired grade-one source is not thereby an
installed grade-two controller. No carrier or row is changed here.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.ReceivingCatalogueRanks
open Transform Value ExtOrd CappedDonor CappedDonor.Ref
open LadderScalarRendering
noncomputable section

/-- A tracked monotone encoding with a monotone inverse preserves finite ranks. -/
theorem fieldRank_of_leftInverse {X} [Fintype X] (p)
    {f g} (hf : Monotone f) (hg : Monotone g)
    (hfbot : f ⊥ = ⊥) (hgbot : g ⊥ = ⊥)
    (hinv : ∀ d, g (f (p d)) = p d) (d : X) :
    fieldRank (fun e => f (p e)) d = fieldRank p d := by
  classical
  change ((values _).filter _).card =
    ((values p).filter _).card
  rw [show (values fun e => f _).filter _ =
      ((values p).filter (· ≤ p d)).image f by
    ext
    constructor
    · intro hy
      obtain ⟨hyval, hyle⟩ := Finset.mem_filter.mp hy
      obtain ⟨hypos, e, rfl⟩ := mem_values.mp hyval
      refine Finset.mem_image.mpr ⟨p e,
        Finset.mem_filter.mpr ⟨mem_values.mpr (by grind), ?_⟩, rfl⟩
      simpa [hinv] using hg hyle
    intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxval, hxle⟩ := Finset.mem_filter.mp hx
    obtain := mem_values.mp hxval
    exact Finset.mem_filter.mpr ⟨mem_values.mpr (by grind), hf hxle⟩]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  obtain := mem_values.mp (Finset.mem_filter.mp hx).1
  obtain := mem_values.mp (Finset.mem_filter.mp hy).1
  grind

/-- Paired-slot normalization preserves all ranks, not just the bottom pattern. -/
theorem fieldRank_normalize {X} [Fintype X] (j p)
    (hp : ∀ d, p d ≠ ⊤) (d : X) :
    fieldRank (PairedSlotEncoding.normalize j p) d = fieldRank p d := by
  let f := PairedSlotIncoming.encoder j (PairedSlotEncoding.values p)
  let g := PairedSlotDecoder.decode j (PairedSlotEncoding.values p) ∅ ⊥
  have hf := PairedSlotIncoming.encoder_bounded j (PairedSlotEncoding.values p)
  have hg : Witness (gTop j) g :=
    by grind [PairedSlotDecoder.decode_witness, selfVis_bot]
  have hinv (e ) : g (f (p e)) = p e := by
    dsimp [f, g]
    rw [PairedSlotIncoming.encoder_profile]
    grind [PairedSlotDecoder.decode_normalize, selfVis_bot]
  have h := fieldRank_of_leftInverse p hf.mono hg.mono hf.bot hg.bot hinv d
  simp_all [PairedSlotIncoming.encoder_profile]

end
end VaughtConjecture.Knight.ReceivingCatalogueRanks
