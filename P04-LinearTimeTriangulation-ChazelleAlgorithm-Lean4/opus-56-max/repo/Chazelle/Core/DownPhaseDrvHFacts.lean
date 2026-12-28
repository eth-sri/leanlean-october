module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRHostSpec
public import Chazelle.Core.DownPhaseMathRec
public import Chazelle.Core.DownPhaseMathHost
public import Chazelle.Core.GranNF
public import Chazelle.Core.RestoreTRead

/-!
# Down-phase driver, host RAM (D3a), part 1: the facts about the region

For region `r` of `N = buildNF I Q L E` (interior model `I` of `Q`, valid sorted input, at least
one chord, degree `≤ 4`), the host RAM only needs the combinatorial facts `HFacts Q.n N r`:

* the region lists at most `5` arcs and at most `4` exit chords (`region_arcs_le_of`, the
  alternation of arcs and exit chords, `WalkAx.arcs_bound`);
* its arcs and exit chords are valid record indices;
* the ends of its arcs and of its exit chords lie on walk edges `< n`, at height codes `≤ n`
  (they are chord positions, `DownMath.arc_pos`, `DownMath.chordPos_attach`).

`hfacts_of` proves them from the precondition of `DrvR.HostRamSpec`.
-/

namespace Chazelle.Core.DrvH

@[expose] public section

variable {Q : Polygon} {r : ℕ}

/-- **The facts about region `r` of `N`** used by the host RAM. -/
structure HFacts (n : ℕ) (N : NF) (r : ℕ) : Prop where
  hr : r < N.nRegions
  hA : (N.region r).arcs.length ≤ 5
  hK : (N.region r).chords.length ≤ 4
  harc : ∀ j ∈ (N.region r).arcs, j < N.arcs.length ∧ (N.arc j).s.edge < n ∧
    (N.arc j).s.hgt ≤ n ∧ (N.arc j).e.edge < n ∧ (N.arc j).e.hgt ≤ n
  hch : ∀ i ∈ (N.region r).chords, i < N.nChords ∧ (N.chord i).lp < n ∧ (N.chord i).rp < n ∧
    (N.chord i).h + 1 ≤ n

/-- **A region lists at most five arcs** (degree `≤ 4`; any model satisfying the walk axioms). -/
theorem region_arcs_le_of {M : Model} {N : NF} (hM : WalkAx M) (hN : M.IsNF Q N)
    (hdeg : M.DegLe (N.F M Q) 4) (hr : r < N.regions.length) :
    (N.region r).arcs.length ≤ 5 := by
  classical
  obtain ⟨hF, -, -, reg, hR, -, hA, hRs, -⟩ := hN
  have hnd := (hRs r hr).2.2.1
  set L := (N.region r).arcs
  set_f
  have_hmem_2
  obtain ⟨hfin, hcard⟩ := hM.arcs_bound hF.2.1 hF.1 (hR.1 r hr)
  have hdg := hdeg _ (hR.1 r hr)
  have_hL_4
  have h1 : ({j | j ∈ L}).ncard = (f '' {j | j ∈ L}).ncard :=
    (Set.InjOn.ncard_image (by
      intro j hj j' hj' hjj
      obtain ⟨h1, h2⟩ := hmem j hj
      obtain ⟨h1', h2'⟩ := hmem j' hj'
      exact hA.2.1 j j' h1 h1' (h2.trans h2'.symm) (congrArg Prod.fst hjj))).symm
  have h2 := Set.ncard_le_ncard (show f '' {j | j ∈ L} ⊆ {ab : ℝ × ℝ | M.IsArc (N.F M Q) (reg r) ab.1 ab.2} by
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := hmem j hj
      have := (hA.1 j h1).2
      grind) hfin
  omega

/-- **The facts about region `r`** of the interior normal form `buildNF I Q L E`. -/
theorem hfacts_of (hQ : Q.Simple) {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}
    (hLne : L ≠ []) (hL : Q.interiorModel.ChordTriplesOK Q L)
    (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (Q.interiorModel.codeLe Q L))
    (hdeg : Q.interiorModel.DegLe
      ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) 4)
    (hr : r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions) :
    HFacts Q.n (BuildNF.buildNF Q.interiorModel Q L E) r := by
  set N := BuildNF.buildNF Q.interiorModel Q L E with hNdef
  have hN : Q.interiorModel.IsNF Q N := auto DownMath.isNF_build
  have hpos : ∀ x : WPos, DownMath.ChordPos N x → x.edge < Q.n ∧ x.hgt ≤ Q.n := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨-, hA, -, eh, hh, -⟩ := auto DownMath.chordPos_attach
    exact ⟨DownMath.walk_n Q ▸ hA.1, by omega⟩
  obtain ⟨-, -, -, reg, hRC, -, hAO, hRO, -, hh, -⟩ := id hN
  refine ⟨hr, auto region_arcs_le_of (walkAx_interiorModel hQ), ?_, fun j hj => ?_, fun i hi => ?_⟩
  · rw [← auto Gran.deg_region]
    exact hdeg _ (hRC.1 r hr)
  · have hj' := ((hAO.2.2.2 r hr j).1 hj).1
    obtain ⟨hs⟩ := auto DownMath.arc_pos
    grind
  · have hi' := ((hRO r hr).1 i).1 hi |>.1
    have h1 := hpos _ ⟨i, hi', Or.inl rfl⟩
    have h2 := hpos _ ⟨i, hi', Or.inr rfl⟩
    grind [CRec.rpos, CRec.lpos]
