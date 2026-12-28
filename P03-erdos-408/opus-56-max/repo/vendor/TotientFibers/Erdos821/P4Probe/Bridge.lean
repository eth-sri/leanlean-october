module

public import Erdos821.P4Probe.CancellationTasks

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

/-- Verbatim task definition; the lead bridges by definitional equality. -/
def SymmetricProbeTask  :=
  Blueprint.ComparisonEstimate → Blueprint.Graph.IdealConstruction

def analyticGeometry (F : FixedData) : Blueprint.Analytic.Geometry where
  a := F.a
  b := F.b
  c := F.c
  d := F.d
  c₀ := F.c₀
  C₀ := F.C₀
  vmin := F.vMin
  vmax := max F.vMin F.vMax
  q := F.q
  ell := F.ell
  ordered := ⟨F.a_pos, F.ab, F.bc, F.cd, by convert F.d_lt using 1; norm_num⟩
  positive := ⟨F.c₀_pos, F.C₀_pos, F.vMin_pos, le_max_left ..⟩
  damping := ⟨F.q_pos, F.q_lt⟩
  marks := F.ell_pos

variable (P : PrimeGroups)

@[simp] lemma analyticGroups_mass (g : P.Group) :
    Blueprint.Analytic.mass (analyticGroups P) g = P.V g := by
  simp [Blueprint.Analytic.mass, PrimeGroups.V, analyticGroups, one_div]

@[simp] lemma bigGroup_card :
    Fintype.card P.BigGroup = P.bigGroups.card := (Fintype.card_subtype _).trans (by
    simp only [PrimeGroups.bigGroups])
