module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseTransWt

/-!
# WP-M (T, part 7): the transition theorem

For a simple polygon `Q` with distinct vertex heights and its top chain `C`, a chord family `F₀`
of `chainModel C` that is `γ`-semigranular with degree at most `D` gives, by clipping its chords
to the interior of `Q` (`pieces Q F₀`), a chord family of the interior model (T1) with degree at
most `D` (T2), weight at most `2γ + 1` (T3) and at most `|F₀|` chords (T4) (`transition`).
-/

namespace Chazelle.Core.Trans

@[expose] public section

variable {F₀ : Set (Set Point)} {γ d : ℕ}

variable {Q : Polygon} {C : Chain}

section
variable (hQ : Q.Simple) (T : Top Q C) (hD : DistinctH Q) (hF₀ : C.model.ChordFamily C.P F₀)
  (hγ : C.model.Semigranular F₀ γ)
include hQ T hD hF₀ hγ

/-- **(T3) Semigranularity after the transition.** -/
theorem semigranular_pieces :
    Q.interiorModel.Semigranular (pieces Q F₀) (2 * γ + 1) := by
  obtain ⟨c₀, h6, hle, hvtx⟩ := auto exists_shift
  intro V hV
  obtain ⟨U, hU, hVU⟩ := exists_chain_region hQ T hF₀.2.1 hV
  apply csSup_le'
  rintro _ ⟨⟨a⟩, hab, rfl⟩
  have := auto arcWt_le_trans ⟨h6, hle, hvtx⟩ T hQ (by rw [T.hP]; omega) hF₀.2.1 hF₀.1
  have hw := hγ U hU
  grind

/-- **The transition** (T1–T4). -/
theorem transition
    (hd : C.model.DegLe F₀ d) :
    Q.interiorModel.ChordFamily Q (pieces Q F₀) ∧
      Q.interiorModel.DegLe (pieces Q F₀) d ∧
      Q.interiorModel.Semigranular (pieces Q F₀) (2 * γ + 1) ∧
      (pieces Q F₀).ncard ≤ F₀.ncard := by
  have_hmn_2
  have hh := hD C.m 0 (by omega) (by omega) (by omega)
  obtain ⟨hfam, hcard⟩ := auto chordFamily_pieces
  exact ⟨hfam, degLe_pieces hQ T hh hF₀ hd, semigranular_pieces hQ T hD hF₀ hγ, hcard⟩
