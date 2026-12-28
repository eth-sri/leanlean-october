module

public import Erdos821.P3Clean.RawNormAssembly
public import Erdos821.P3Clean.Baseline

/-! Positivity of the between-map measure once all big baselines are positive. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.Group)

theorem tiltedMu_pos (p)
    (hb : 0 < baselinePrime F n p.val) : 0 < tiltedMu F P n g p := by
  rw [tiltedMu_eq_mu_mul]
  exact mul_pos (mu_pos g p) (inv_pos.mpr hb)

theorem groupMemoryMass_nonneg (hb : ∀ p : P.Prime g, 0 < baselinePrime F n p.val) (z) :
    0 ≤ P.groupMemoryMass F n g z := by
  classical
  unfold PrimeGroups.groupMemoryMass
  apply div_nonneg
  · apply Multiset.prod_nonneg
    intro r hr
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hr
    grind [tiltedMu_pos]
  · positivity
