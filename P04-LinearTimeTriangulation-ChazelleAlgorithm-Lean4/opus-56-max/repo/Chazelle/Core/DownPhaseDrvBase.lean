module

public import Chazelle.Auto
public import Chazelle.Core.FactsFullDegInt

/-!
# Down-phase driver, B-M1: a missing vertex chord lies in one region

At the base of the down phase, the driver completes the interior family `S` by the vertex chords
it misses, region by region.  **B-M1** (`full_in_region`): a vertex chord of `Q` not in `S` meets
no chord of `S` inside the domain (two interior chords sharing a domain point are equal), so its
domain part lies in one region of `S`.  Design: `docs/design-downphase-driver.md` §4.4.
-/

namespace Chazelle.Core.DownDrv

@[expose] public section

open Set
open Chazelle.Chain (IsHChordIn freeIn regionsIn)
open Chazelle.Visibility (hseg chords)

variable {Q : Polygon} {S : Set (Set Point)}

/-- **B-M1: a vertex chord not in `S` lies in one region of `S`.** -/
theorem full_in_region (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    {c : Set Point} (hc : c ∈ chords Q) (hcS : c ∉ S) :
    ∃ R ∈ Q.interiorModel.regions S, c ∩ Q.interiorModel.D ⊆ R ∧
      (c ∩ Q.interiorModel.D).Nonempty := by
  set D := Q.interiorModel.D with hD
  have hHC := FullDegInt.hc_full hQ hc
  obtain ⟨y, a, b, hch, rfl⟩ := hHC
  have hab := hch.lt
  -- the domain part of the chord is its open part
  have hsubD : (fun x : ℝ => ((x, y) : Point)) '' Ioo a b ⊆ hseg y a b ∩ D := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨rfl, h1.le, h2.le⟩, hch.open_mem x h1 h2⟩
  -- it avoids the chords of `S`
  have hfree : (fun x : ℝ => ((x, y) : Point)) '' Ioo a b ⊆ freeIn D S := by
    intro w hw
    obtain ⟨hwc, hwD⟩ := hsubD hw
    refine ⟨hwD, ?_⟩
    rintro ⟨e, he, hwe⟩
    obtain ⟨y', a', b', hch', rfl⟩ := hFam.2.1 he
    have := auto FullDegInt.eq_of_common ⟨y, a, b, hch, rfl⟩ ⟨y', a', b', hch', rfl⟩
    grind
  set z₀ : Point := ((a + b) / 2, y)
  refine ⟨connectedComponentIn (freeIn D S) z₀, ⟨z₀, hfree (by grind), rfl⟩, ?_, ⟨z₀, hsubD (by grind)⟩⟩
  exact (show hseg y a b ∩ D ⊆ (fun x : ℝ => ((x, y) : Point)) '' Ioo a b by
      rintro w ⟨hw, hwD⟩
      obtain ⟨h1⟩ := auto FullDegInt.open_of_mem
      exact ⟨w.1, by grind, Prod.ext rfl hw.1.symm⟩).trans (auto (isPreconnected_Ioo.image _ (by fun_prop : Continuous fun x : ℝ => ((x, y) : Point)).continuousOn).subset_connectedComponentIn)
