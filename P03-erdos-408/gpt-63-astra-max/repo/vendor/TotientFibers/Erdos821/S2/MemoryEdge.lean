module

public import Erdos821.Blueprint.Graph

/-! The literal finite-choice ghost kernel on multiset memory states. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

section
variable {g : P.Group}

section
variable (z : P.Memory g)

/-- Particle indices retain their multiplicity when numerical particles coincide. -/
def memoryEntry (i : Fin z.card) : P.Particle g :=
  z.toList.get ⟨i.val, by simp⟩

def zeroMemoryIndices : Finset <| Fin z.card :=
  Finset.univ.filter fun i => (memoryEntry z i).2 = 0

def deleteMemoryIndices (A : Finset <| Fin z.card) : P.Memory g :=
  ((Finset.univ \ A).toList.map <| memoryEntry z : List (P.Particle g))

end

def zeroBirthBatch {b : ℕ} (p : Fin b → P.Prime g) : P.Memory g :=
  (List.ofFn fun i => (⟨p i, 0⟩ : P.Particle g) : List (P.Particle g))

end

/-- A matrix entry only needs batches no longer than its target memory. -/
abbrev GhostChoice {M : ℕ} (s t : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) ×
    ((b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) ×
      ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val))

def ghostChoiceValid {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : Prop :=
  ∀ g : P.BigGroup,
    c.1 g ⊆ zeroMemoryIndices (s.2.2 g) ∧
    deleteMemoryIndices (s.2.2 g) (c.1 g) + zeroBirthBatch (c.2.2 g) = t.2.2 g

section
variable (F : FixedData)

/-- The source paper's coefficient, with all divisions performed in ℝ. -/
def ghostChoiceWeight (n : ℕ) (rho : ℝ) (i : Fin <| n + 1)
    {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℝ :=
  ∏ g : P.BigGroup,
    (-eta F n i / rho) ^ (c.1 g).card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices <| s.2.2 g).card - (c.1 g).card) *
    (c.2.1 g |>.val.factorial : ℝ)⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
    ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)

variable (J n : ℕ) (rho : ℝ) (i : Fin <| n + 1)
  (phi : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ)
  (s t : P.MemoryState <| J + F.ell)

/-- Local multipliers are inserted before any signed choices are combined. -/
def memoryGhostKernel : ℂ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then (ghostChoiceWeight F n rho i c : ℂ) * phi s t c else 0
  else 0

def absoluteMemoryGhostKernel : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| else 0
  else 0

end

def ghostBirthCount {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℕ :=
  ∑ g : P.BigGroup, (c.2.1 g).val

/-- A scale d multiplies each original ghost birth by d; d=2 is used for tails. -/
def absoluteScaledMemoryGhostKernel (F : FixedData) (J n : ℕ) (rho d : ℝ)
    (i : Fin <| n + 1) (s t : P.MemoryState <| J + F.ell) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0
  else 0

/-- The factorial adjoint swaps birth and termination normalizations. -/
def ghostReversalFactor (d : ℝ) {M : ℕ} (s t : P.MemoryState M) : ℝ :=
  ∏ g : P.BigGroup, (d * P.V g.val) ^
    ((s.2.2 g |>.card : ℤ) - (t.2.2 g |>.card : ℤ))

/-- Modulus-one birth phases or performed-address indicators are dominated
by the absolute choices, including on numerical memory diagonals. -/
theorem memoryGhostKernel_norm_le (F : FixedData) (J n : ℕ) (rho : ℝ) (i : Fin <| n + 1)
    (phi : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t : P.MemoryState <| J + F.ell) :
    ‖memoryGhostKernel F J n rho i phi s t‖ ≤ absoluteMemoryGhostKernel F J n rho i s t := by
  by_cases h : s.1 = t.1 ∧ s.2.1 = t.2.1
  · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, ite_eq_left h]
    exact le_trans (norm_sum_le _ _) (by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : ghostChoiceValid c
        · simp only [ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          simpa using mul_le_mul_of_nonneg_left (hphi s t c) <| abs_nonneg <| ghostChoiceWeight F n rho i c
        · simp [*])
  · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, ite_eq_right h, norm_zero, le_refl]

end

/-! The literal edge choices for active lists and pending memory. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

inductive TransferMode where
  | all
  | clean
  | dirty
  deriving DecidableEq

section
variable (delta : ℤ)

def translateParticle {g : P.Group} (z : P.Particle g) : P.Particle g :=
  ⟨z.1, z.2 + (delta : ZMod z.1.val)⟩

def translateMemory {g : P.Group} (z : P.Memory g) : P.Memory g :=
  z.map <| translateParticle delta

def translateSmallResidues (y : P.SmallResidues) : P.SmallResidues :=
  fun g p => y g p + (delta : ZMod p.val)

end

section
variable {M : ℕ} (π : P.Permutations M) (s : P.MemoryState M)

def permuteActive : P.MemoryState M :=
  (s.1, P.act π s.2.1, s.2.2)

abbrev TransferChoice :=
  ((g : P.BigGroup) → Finset (Fin M)) ×
    ((A : (g : P.BigGroup) → Finset (Fin M)) ×
      ((g : P.BigGroup) → (i : {i : Fin M // i ∈ A g}) → Fin (s.2.2 g).card))

end

/-- Both endpoint permutations, pattern/free labels and canonical transfer choices. -/
abbrev EdgeChoice (A : Model F P J m) (s : P.MemoryState <| J + F.ell) :=
  P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
    Fin A.patternCount × P.Aux J × TransferChoice s

section
variable {M : ℕ}

def transferModeAccept {s : P.MemoryState M} (mode : TransferMode)
    (c : TransferChoice s) : Prop :=
  match mode with
  | .all => True
  | .clean => ∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅
  | .dirty => ∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅

def storedMemory {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset <| Fin M) : P.Memory g :=
  (B.toList.map fun i => (⟨a i, 0⟩ : P.Particle g) : List (P.Particle g))

def retrievedIndices {s : P.MemoryState M} (c : TransferChoice s) (g : P.BigGroup) :
    Finset <| Fin (s.2.2 g).card := Finset.univ.image <| c.2.2 g

end

def edgeForward {n : ℕ} (i : Fin n) : Bool := i.val % 2 == 0

def edgeDelta (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (a : P.Labels <| J + F.ell) (u : P.Aux J) : ℤ :=
  if forward then A.k * (ν.D a u : ℤ) else -(A.k * (ν.D a u : ℤ))

def smallOmega (y : P.SmallResidues) : ℕ :=
  ∑ g : P.SmallGroup, (Finset.univ.filter fun p : P.Prime g.val => y g p = 0).card

def smallDamping (F : FixedData) (J : ℕ) (y : P.SmallResidues) : ℝ :=
  F.q ^ (((smallOmega y : ℝ) - (J + F.ell) * Fintype.card P.SmallGroup) / 2)

def smallTargetFactor (F : FixedData) : ℝ :=
  ∏ g : P.SmallGroup, P.V g.val ^ (-(F.ell : ℤ))

def freshBigFactor (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin <| J + F.ell))
    (a : P.Labels <| J + F.ell) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
    if ν.shared g.val i ∨ i ∈ prom g then 1 else tiltedMu F P n g.val <| a g.val i

/-- Retrievals refer only to old source indices; stores cannot be promoted here. -/
def rawEdgeValid (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState <| J + F.ell) (c : TransferChoice s) : Prop :=
  let delta := edgeDelta A ν forward s.2.1 u
  P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
  ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
  t.1 = translateSmallResidues delta s.1 ∧
  ∀ g : P.BigGroup,
    (∀ i ∈ c.1 g, ¬ ν.shared g.val i ∧ ¬ (s.2.1 g.val i).val ∣ ν.D s.2.1 u) ∧
    (∀ i ∈ c.2.1 g, ¬ ν.shared g.val i) ∧
    Function.Injective (c.2.2 g) ∧
    (∀ i : {i : Fin (J + F.ell) // i ∈ c.2.1 g},
      let z := memoryEntry (s.2.2 g) <| c.2.2 g i
      z.1 = t.2.1 g.val i.val ∧ z.2 + (delta : ZMod z.1.val) = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u) ∧
    t.2.2 g = translateMemory delta
      (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g) + storedMemory (s.2.1 g.val) (c.1 g))

/-- Small endpoints stay physical; big endpoints use fresh/promoted birth weights. -/
def rawEdgeWeight (_A : Model F P J m) (n : ℕ) (rho : ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState <| J + F.ell) (c : TransferChoice s) : ℝ :=
  ν.auxMass u * freshBigFactor F n ν c.2.1 t.2.1 *
    (∏ g : P.BigGroup, P.V g.val ^ (-(c.2.1 g |>.card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices <| s.2.2 g).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices <| t.2.2 g).card))

section
variable (A : Model F P J m)

def edgeChoiceCoefficient (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState <| J + F.ell) (c : EdgeChoice A s) : ℂ :=
  let ss := permuteActive c.1 s
  let tt := permuteActive c.2.1 t
  let ν := A.pattern c.2.2.1
  let u := c.2.2.2.1
  let transfers := c.2.2.2.2
  let forward := edgeForward i
  let D := ν.D ss.2.1 u
  let z := ν.coefficient (P.restrictBig ss.2.1) (P.restrictBig tt.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star <| ν.coefficient (P.restrictBig tt.2.1) (P.restrictBig ss.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  (rawEdgeWeight A n rho ν u ss tt transfers : ℂ) * (if forward then z else zr) *
    phase (theta * (edgeDelta A ν forward ss.2.1 u : ℝ))

def edgeChoiceValid (mode : TransferMode) {n : ℕ} (i : Fin n)
    (s t : P.MemoryState <| J + F.ell) (c : EdgeChoice A s) : Prop :=
  rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 ∧
  transferModeAccept mode c.2.2.2.2

end

def edgeSymmetryFactor (P : PrimeGroups) (M : ℕ) : ℝ :=
  ((Fintype.card <| P.Permutations M : ℝ) ^ (2 : ℕ))⁻¹

section
variable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (mode : TransferMode)
  (phi : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ)
  (s t : P.MemoryState <| J + F.ell)

def memoryEdgeKernel : ℂ :=
  (edgeSymmetryFactor P <| J + F.ell : ℂ) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0

def absoluteMemoryEdgeKernel : ℝ :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0

end

theorem edgeSymmetryFactor_nonneg (P : PrimeGroups) (M : ℕ) :
    0 ≤ edgeSymmetryFactor P M := by
  unfold edgeSymmetryFactor
  positivity

section
variable (delta : ℤ) {g : P.Group} (z : P.Memory g)

theorem translateMemory_card :
    (translateMemory delta z).card = z.card := Multiset.card_map _ _

theorem deleteMemoryIndices_card (B : Finset <| Fin z.card) :
    (deleteMemoryIndices z B).card = z.card - B.card := by
  simp [deleteMemoryIndices, Finset.card_sdiff_of_subset <| Finset.subset_univ B]

end

theorem storedMemory_card {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset <| Fin M) : (storedMemory a B).card = B.card := by
  simp [storedMemory]

theorem retrievedIndices_card {M : ℕ} {s : P.MemoryState M}
    (c : TransferChoice s) (g : P.BigGroup) (hc : Function.Injective <| c.2.2 g) :
    (retrievedIndices c g).card = (c.2.1 g).card := by
  simp [retrievedIndices, Finset.card_image_of_injective _ hc]

theorem rawEdgeValid_memory_card (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState <| J + F.ell)
    (c : TransferChoice s) (hc : rawEdgeValid A ν forward u s t c) (g : P.BigGroup) :
    (t.2.2 g).card = (s.2.2 g).card - (c.2.1 g).card + (c.1 g).card := by
  obtain ⟨_, _, _, _, _, hg⟩ := hc
  obtain ⟨_, _, hi, _, ht⟩ := hg g
  rw [ht, translateMemory_card, Multiset.card_add, deleteMemoryIndices_card,
    storedMemory_card, retrievedIndices_card c g hi]

theorem transferModeAccept_dirty_iff {M : ℕ} {s : P.MemoryState M}
    (c : TransferChoice s) :
    transferModeAccept .dirty c ↔ ¬ transferModeAccept .clean c := by
  change (∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅) ↔ ¬ (∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅)
  simp only [not_forall, not_and_or]

variable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (mode : TransferMode)
  (phi : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ)
  (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t : P.MemoryState <| J + F.ell)

include hphi in
/-- Every individual multiplier is dominated before the edge choices are summed. -/
theorem memoryEdgeKernel_norm_le :
    ‖memoryEdgeKernel A n rho theta i mode phi s t‖ ≤
      absoluteMemoryEdgeKernel A n rho theta i mode s t := by
  simp only [memoryEdgeKernel, absoluteMemoryEdgeKernel, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| edgeSymmetryFactor_nonneg P <| J + F.ell]
  apply mul_le_mul_of_nonneg_left _ <| edgeSymmetryFactor_nonneg P <| J + F.ell
  exact le_trans (norm_sum_le _ _) (by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : edgeChoiceValid A mode i s t c
      · simp only [ite_eq_left hc, norm_mul]
        simpa using mul_le_mul_of_nonneg_left (hphi s t c)
          <| norm_nonneg <| edgeChoiceCoefficient A n rho theta i s t c
      · simp [*])

theorem memoryEdgeKernel_all :
    memoryEdgeKernel A n rho theta i .all phi s t =
      memoryEdgeKernel A n rho theta i .clean phi s t +
        memoryEdgeKernel A n rho theta i .dirty phi s t := by
  simp only [memoryEdgeKernel, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [edgeChoiceValid, transferModeAccept, and_true]
  by_cases hv : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2
  · grind
  · simp [hv]

end Erdos821.S2Core
