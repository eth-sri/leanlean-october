module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseMirrorExtract
public import Chazelle.Core.DownPhaseStepMain

/-!
# Down-phase driver math: one level for arbitrary region chains (both orientations)

`DownStep.downStep` is stated for the host chains `hostChain Q S R (g R)`.  The driver writes, for
each region `R`, a chain `C R` over its host (a list of increasing runs and points); when `Q` is
clockwise that chain is the mirror of the host chain of the mirrored region (F-D7).  The level
theorem only needs the extraction facts `ExtractOK Q S R (C R)` (`DownPhaseMirrorExtract`):

* `downStepG`: X1–X4 for all regions at once, for any region chains with `ExtractOK`;
* `downStepG_level`: the level instance (`d₀ = 4`, `D = D_H`, `γ₁ = gamma1 μ`);
* `extractOK_region`: `ExtractOK` for a chain of either orientation (the counterclockwise host
  chain, or a chain whose mirror is the host chain of the mirrored region).
-/

namespace Chazelle.Core.DownDrv

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (ChordSystem freeIn regionsIn TouchesIn)
open DownStep

variable {Q : Polygon} {S : Set (Set Point)}

/-- **The down step for arbitrary region chains** (X1–X4 for all regions at once): given, for
every region `R` of `S`, a chain `C R` with the extraction facts and a chord family `F R` of
`chainModel (C R)` of degree `≤ D`, `γ`-semigranular, the family `stepFam Q S F` is an interior
chord family of degree `≤ D + d₀`, `γ`-semigranular, whose new chords come from the `F R`. -/
theorem downStepG (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    {d₀ D γ : ℕ} (hdeg : Q.interiorModel.DegLe S d₀) (C : Set Point → Chain)
    (F : Set Point → Set (Set Point))
    (hEx : ∀ R ∈ Q.interiorModel.regions S, ExtractOK Q S R (C R))
    (hF : ∀ R ∈ Q.interiorModel.regions S,
      (C R).model.ChordFamily Q (F R) ∧ (C R).model.DegLe (F R) D ∧
        (C R).model.Semigranular (F R) γ) :
    Q.interiorModel.ChordFamily Q (stepFam Q S F) ∧
      Q.interiorModel.DegLe (stepFam Q S F) (D + d₀) ∧
      Q.interiorModel.Semigranular (stepFam Q S F) γ ∧
      stepFam Q S F \ S ⊆ ⋃ R ∈ Q.interiorModel.regions S, F R := by
  set I := Q.interiorModel with hI
  set T := stepFam Q S F with hT
  have_hM_4
  have hloc : ∀ R hR, ∀ c ∈ Extract.kept R (F R), c ∈ I.Adm ∧ c ∩ I.D ⊆ R :=
    fun R hR c hc => (hEx R hR).loc (hF R hR).1.2.1 c hc
  have hmem : ∀ c, c ∈ T → c ∈ S ∨ ∃ R ∈ I.regions S, c ∈ Extract.kept R (F R) := by
    rintro c (hc | hc)
    · grind
    · obtain ⟨R⟩ := mem_iUnion₂.1 hc
      grind
  have hkT : ∀ R ∈ I.regions S, Extract.kept R (F R) ⊆ T := fun R hR c hc =>
    Or.inr (auto mem_iUnion₂.2)
  have hTfin : T.Finite :=
    hFam.1.union (((hM.sys S hFam.2.1 hFam.1).regionsIn_finite hM.preconn hM.nonempty subset_rfl).biUnion fun R hR => (hF R hR).1.1.subset fun c hc => hc.1)
  have hTadm : T ⊆ I.Adm := fun c hc => by
    rcases hmem c hc with hcS | ⟨R⟩
    · exact hFam.2.1 hcS
    grind
  have hX4 : T \ S ⊆ ⋃ R ∈ I.regions S, F R := by
    rintro c ⟨hc, hcS⟩
    rcases hmem c hc with h | ⟨R, hR, hcR⟩
    · grind
    · exact mem_iUnion₂.2 ⟨R, hR, hcR.1⟩
  have hST : S ⊆ T := subset_union_left
  have key : ∀ V ∈ I.regions T, I.deg T V ≤ D + d₀ ∧ I.weight T V ≤ γ := by
    intro V hV
    obtain_v
    have hVS : V ⊆ freeIn I.D S :=
      (Chazelle.Chain.regionsIn_subset hV).trans (Chazelle.Chain.freeIn_anti I.D hST)
    set R := connectedComponentIn (freeIn I.D S) v with hRdef
    have hR : R ∈ I.regions S := ⟨v, hVS hv, rfl⟩
    have hVR : V ⊆ R :=
      (Chazelle.Chain.regionsIn_isPreconnected hV).subset_connectedComponentIn hv hVS
    set G := S ∪ Extract.kept R (F R) with hG
    have hSG : S ⊆ G := subset_union_left
    have hGT : G ⊆ T := by grind
    have hK : OutOther I.D S G T R := by
      grind [OutOther, Model.regions]
    obtain ⟨U, hU, hVU⟩ := (hEx R hR).region (region_restrict hSG hGT hR hK hV hVR) hVR
    refine ⟨?_, ?_⟩
    · rw [show I.deg T V = I.deg G V by
          unfold Model.deg
          rw [exits_restrict (hM.sys T hTadm hTfin) hST hGT hR hK hVR]]
      have h1 : I.deg G V ≤ (C R).model.deg (F R) U + I.deg S R :=
        (hEx R hR).deg (hF R hR).1.2.1 (hF R hR).1.1 hVR hVU
      grind [Model.DegLe]
    · rw [weight_restrict hM hTadm hTfin hSG hGT hR hK hV hVR]
      exact (auto (hEx R hR).weight (hF R hR).1.2.1 (hF R hR).1.1).trans
        ((hF R hR).2.2 U hU)
  grind [Model.Semigranular, Model.DegLe, Model.ChordFamily, Extract.kept]
