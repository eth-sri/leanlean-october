module

public import Erdos821.P4Probe.SelectedTuples

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (g : Fin P.count)

def kFalse  :=
  if h : P.big g = true then
    if block ⟨g, h⟩ = false then (ν.changed g).card else 0
  else 0

def kTrue  :=
  if h : P.big g = true then
    if block ⟨g, h⟩ = true then (ν.changed g).card else 0
  else 0

lemma kFalse_le : kFalse ν block g ≤ m := by
  unfold kFalse
  split_ifs with h1 h2
  · exact (ν.bound g).trans (by omega)
  · omega
  · omega

lemma kTrue_le : kTrue ν block g ≤ m := by
  unfold kTrue
  split_ifs with h1 h2
  · exact (ν.bound g).trans (by omega)
  · omega
  · omega

section
variable (hs : g ∈ (P4Probe.analyticGroups P).small)
include hs

lemma kFalse_small :
    kFalse ν block g = 0 := by
  have hb : P.big g = false := by
    simpa [PrimeGroups.smallGroups] using show g ∈ P.smallGroups from hs
  unfold kFalse
  grind

lemma kTrue_small :
    kTrue ν block g = 0 := by
  have hb : P.big g = false := by
    simpa [PrimeGroups.smallGroups] using show g ∈ P.smallGroups from hs
  unfold kTrue
  grind

end

end

lemma choiceBase_changed_nonempty (hj : m ≤ J)
    (c) (g)
    (hne : (c g).Nonempty) :
    (((choiceBase hj c : Pattern P J ell m).changed g.val).Nonempty) := by
  have himg : ((c g).image (Fin.castLE hj)).Nonempty :=
    hne.image _
  have heq : (choiceBase hj c : Pattern P J ell m).changed g.val =
      (c g).image (Fin.castLE hj) := by
    simp [choiceBase, liftChoice, g.property]
  grind

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

lemma sideCounts_false_eq :
    selectedCounts (patternAuxCoordinates ν block false) = kFalse ν block := by
  funext g
  unfold selectedCounts kFalse patternAuxCoordinates
  grind

lemma sideCounts_true_eq :
    selectedCounts (patternAuxCoordinates ν block true) = kTrue ν block := by
  funext g
  unfold selectedCounts kTrue patternAuxCoordinates
  grind
