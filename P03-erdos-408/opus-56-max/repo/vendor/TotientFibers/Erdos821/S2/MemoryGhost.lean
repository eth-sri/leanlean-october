module

public import Erdos821.Blueprint.Graph

/-! The literal finite-choice ghost kernel on multiset memory states. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

section
variable {g : P.Group}

section
variable (z : P.Memory g)

/-- Particle indices retain their multiplicity when numerical particles coincide. -/
def memoryEntry (i : Fin z.card) : P.Particle g :=
  z.toList.get ⟨i.val, by simp⟩

def zeroMemoryIndices  :=
  Finset.univ.filter (fun i => (memoryEntry z i).2 = 0)

def deleteMemoryIndices (A : Finset (Fin z.card)) : P.Memory g :=
  (Finset.univ \ A).toList.map (memoryEntry z)

end

def zeroBirthBatch {b } (p : Fin b → P.Prime g) : P.Memory g :=
  (List.ofFn (fun i => (⟨p i, 0⟩)) : List (P.Particle g))

end

/-- A matrix entry only needs batches no longer than its target memory. -/
abbrev GhostChoice {M } (s t : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) ×
    (b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) ×
      ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val)

def ghostChoiceValid {M } {s t : P.MemoryState M} (c : GhostChoice s t)  :=
  ∀ g,
    c.1 g ⊆ zeroMemoryIndices (s.2.2 g) ∧
    deleteMemoryIndices (s.2.2 g) (c.1 g) + zeroBirthBatch (c.2.2 g) = t.2.2 g

section
variable (F : FixedData)

/-- The source paper's coefficient, with all divisions performed in ℝ. -/
def ghostChoiceWeight (n) (rho) (i)
    {M } {s t : P.MemoryState M} (c : GhostChoice s t)  :=
  ∏ g : P.BigGroup,
    (-eta F n i / rho) ^ (c.1 g).card *
    (visitQ F.q n i / rho ^ 2) ^
      ((zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card) *
    ((c.2.1 g).val.factorial : ℝ)⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
    ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)

section
variable (J n : ℕ) (rho : ℝ) (i : Fin (n + 1))

/-- Local multipliers are inserted before any signed choices are combined. -/
def memoryGhostKernel
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (s t)  :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then ghostChoiceWeight F n rho i c * phi s t c else 0
  else 0

def absoluteMemoryGhostKernel
    (s t : P.MemoryState (J + F.ell))  :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| else 0
  else 0

end

end

def ghostBirthCount {M } {s t : P.MemoryState M} (c : GhostChoice s t)  :=
  ∑ g : P.BigGroup, (c.2.1 g).val

/-- A scale d multiplies each original ghost birth by d; d=2 is used for tails. -/
def absoluteScaledMemoryGhostKernel (F : FixedData) (J n) (rho d)
    (i) (s t : P.MemoryState (J + F.ell))  :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0
  else 0

/-- The factorial adjoint swaps birth and termination normalizations. -/
def ghostReversalFactor (d) {M } (s t : P.MemoryState M)  :=
  ∏ g : P.BigGroup, (d * P.V g.val) ^
    ((s.2.2 g).card - ((t.2.2 g).card : ℤ))
