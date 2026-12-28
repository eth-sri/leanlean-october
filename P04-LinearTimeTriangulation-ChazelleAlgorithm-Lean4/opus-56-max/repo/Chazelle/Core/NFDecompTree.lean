module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsTree
public import Chazelle.Core.SpecRam

/-!
# Tree decomposition (WP-C), part 0: the record tree of a normal form

`RecTree N D`: the combinatorial facts about the chord and region records of a valid normal form
that the decomposition needs — every chord record joins two distinct regions `up`, `dn`; the
exit-chord list of a region lists exactly the chords with an endpoint there, without repetition,
at most `D` of them; there is one more region than chords; the record graph is connected.

`recTree_of` derives them from `IsNF` for a good model with the WP-B facts `chordSides` and the
region tree (`ChordSystem.dualGraph_reachable`), and `DegLe`.

`nf_eq_of_nfAt`: two valid normal forms stored at the same handle have the same chords, arcs,
regions, sequence, decomposition and root.
-/

namespace Chazelle.Core.Dec

@[expose] public section

open Relation Set Filter Topology
open Chazelle.Chain (TouchesIn regionsIn DualAdjIn)

variable {i : ℕ}

/-- Two regions are joined by a chord record. -/
def RecAdj (N : NF) (a b : ℕ) : Prop :=
  ∃ i, i < N.nChords ∧ ((N.chord i).up = a ∧ (N.chord i).dn = b ∨ (N.chord i).up = b ∧ (N.chord i).dn = a)

/-- **The record tree** of a normal form, with degree cap `D`. -/
structure RecTree (N : NF) (D : ℕ) : Prop where
  ends_lt : ∀ i, i < N.nChords → (N.chord i).up < N.nRegions ∧ (N.chord i).dn < N.nRegions
  ends_ne : ∀ i, i < N.nChords → (N.chord i).up ≠ (N.chord i).dn
  lists : ∀ r, r < N.nRegions → ∀ i,
    i ∈ (N.region r).chords ↔ i < N.nChords ∧ ((N.chord i).up = r ∨ (N.chord i).dn = r)
  nodup : ∀ r, r < N.nRegions → (N.region r).chords.Nodup
  count : N.nRegions = N.nChords + 1
  conn : ∀ r s, r < N.nRegions → s < N.nRegions → ReflTransGen (RecAdj N) r s
  deg : ∀ r, r < N.nRegions → (N.region r).chords.length ≤ D

theorem getD_of_lt {α : Type*} {l : List α} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  grind

theorem chord_mem {N : NF} (hi : i < N.nChords) : N.chord i ∈ N.chords := by
  unfold NF.chord
  rw [getD_of_lt hi]
  grind

/-- The region graph of a good model, with regions as intermediate nodes. -/
theorem regions_reach {M : Model} {Q : Polygon} {F : Set (Set Point)} (hM : M.GoodModel)
    (hF : M.ChordFamily Q F) {U V : Set Point} (hU : U ∈ M.regions F) (hV : V ∈ M.regions F) :
    ReflTransGen (DualAdjIn M.D F) U V := by
  have hW := walkAx_of_goodModel hM
  have h := (hW.sys F hF.2.1 hF.1).dualGraph_reachable hW.preconn hW.nonempty subset_rfl U hU V hV
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  exact h

section tree

variable {M : Model} {Q : Polygon} {N : NF} {D : ℕ}

section
variable (hM : M.GoodModel) (hN : M.IsNF Q N)
include hM hN

/-- The regions of a chord record: the region above and the region below, distinct, and the only
regions the chord touches. -/
theorem chord_regions {reg : ℕ → Set Point}
    (hcorr : RegionCorr M Q N reg) (hsides : ChordSidesOK M Q N reg) (hi : i < N.nChords) :
    reg (N.chord i).up ≠ reg (N.chord i).dn ∧
      ∀ W ∈ M.regions (N.F M Q), TouchesIn M.D ((N.chord i).toSet M Q) W ↔
        W = reg (N.chord i).up ∨ W = reg (N.chord i).dn := by
  obtain ⟨U, V, hU, hV, hUV, hev, htouch⟩ := chordSides M Q (N.F M Q) hM hN.1 _ ⟨N.chord i, chord_mem hi, rfl⟩
  obtain ⟨z, ⟨hzc, hzD⟩, -⟩ := (htouch U hU).2 (Or.inl rfl)
  obtain ⟨hup, hdn, hs⟩ := hsides i hi
  obtain ⟨ε₀, hε₀, hε⟩ := hs z hzc hzD
  have hev0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, ⟨hUV'⟩, hδ0⟩ := ((hev z hzc hzD).and (show ∀ᶠ δ in 𝓝[>] 0, δ < ε₀ by
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀))).and hev0 |>.exists
  have e1 : reg (N.chord i).up = U := by
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint (hcorr.1 _ hup) hU with e | e
    all_goals grind
  have e2 : reg (N.chord i).dn = V := by
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint (hcorr.1 _ hdn) hV with e | e
    all_goals grind
  grind

/-- **The record tree of a valid normal form** of a good model with degree cap `D`. -/
theorem recTree_of (hD : M.DegLe (N.F M Q) D) :
    RecTree N D := by
  obtain ⟨hfam, hinj, -, reg, hcorr, hsides, -, hregs, -⟩ := id hN
  have hcr := fun i (hi : i < N.nChords) => auto chord_regions
  have hregInj := hcorr.2.1
  -- the touching regions of a chord, as indices
  have htouchIdx : ∀ i, i < N.nChords → ∀ r, r < N.nRegions →
      (TouchesIn M.D ((N.chord i).toSet M Q) (reg r) ↔ (N.chord i).up = r ∨ (N.chord i).dn = r) := by
    intro i hi r hr
    obtain ⟨hup, hdn, -⟩ := hsides i hi
    rw [(hcr i hi).2 _ (hcorr.1 r hr)]
    grind
  have hlists : ∀ r, r < N.nRegions → ∀ i,
      i ∈ (N.region r).chords ↔ i < N.nChords ∧ ((N.chord i).up = r ∨ (N.chord i).dn = r) := by
    intro r hr i
    rw [((hregs r hr).1 i)]
    grind
  -- the chord map is injective and onto the family
  have hF : N.F M Q = (fun i => (N.chord i).toSet M Q) '' Set.Iio N.nChords := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain_i_5
      grind [NF.chord, NF.nChords]
    grind [chord_mem, NF.F]
  have hFcard : (N.F M Q).ncard = N.nChords := by
    have hio : Set.InjOn (fun i => (N.chord i).toSet M Q) (Set.Iio N.nChords) :=
      fun a ha b hb e => by grind
    rw [hF, hio.ncard_image, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hRcard : (M.regions (N.F M Q)).ncard = N.nRegions := by
    have hio : Set.InjOn reg (Set.Iio N.nRegions) := fun a ha b hb e => by grind
    rw [show M.regions (N.F M Q) = reg '' Set.Iio N.nRegions by
        ext U
        constructor
        · intro hU
          obtain ⟨r⟩ := hcorr.2.2 U hU
          grind
        · rintro_r
          exact hcorr.1 r hr, hio.ncard_image, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  obtain ⟨-, hcount, -⟩ := regionTree M Q (N.F M Q) hM hfam
  refine ⟨fun i hi => ⟨(hsides i hi).1, (hsides i hi).2.1⟩,
    by grind, hlists, fun r hr => (hregs r hr).2.1,
    by omega, ?_, ?_⟩
  · -- connectivity
    intro r s hr hs
    have hpath := regions_reach hM hfam (hcorr.1 r hr) (hcorr.1 s hs)
    obtain ⟨b⟩ := (show ∀ W, ReflTransGen (DualAdjIn M.D (N.F M Q)) (reg r) W → W ∈ M.regions (N.F M Q) →
        ∃ b, b < N.nRegions ∧ reg b = W ∧ ReflTransGen (RecAdj N) r b by
        intro W hW
        induction hW with
        | refl => grind
        | tail hAB hBC ih =>
          rename_i B C
          intro _
          obtain ⟨hB, hC, hne, c, hc, h1⟩ := hBC
          obtain ⟨b, hb, rfl, hpb⟩ := ih hB
          obtain ⟨a, ha, rfl⟩ := hcorr.2.2 C hC
          obtain ⟨x, hx, rfl⟩ := hc
          obtain_i_5
          have hci : N.chords[i] = N.chord i := by grind [NF.chord]
          grind [NF.nChords, RecAdj]) _ hpath (hcorr.1 s hs)
    grind
  · -- the degree
    intro r hr
    classical
    have h1 := Set.ncard_le_ncard (show ((N.region r).chords.toFinset.image fun i => (N.chord i).toSet M Q : Set (Set Point)) ⊆
        {c | c ∈ N.F M Q ∧ TouchesIn M.D c (reg r)} by
        intro c hc
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset] at hc
        grind) (auto hfam.1.subset)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup ((hregs r hr).2.1)] at h1
    · exact h1.trans (hD _ (hcorr.1 r hr))
    · intro a ha b hb e
      simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
      grind
