module

public import Erdos821.S2.MemoryGhost

/-! The literal edge choices for active lists and pending memory. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

inductive TransferMode where
  | all
  | clean
  | dirty
  deriving DecidableEq

section
variable (delta : ℤ)

section
variable {g : P.Group}

def translateParticle (z : P.Particle g) : P.Particle g :=
  ⟨z.1, z.2 + delta⟩

def translateMemory (z : P.Memory g) : P.Memory g :=
  z.map (translateParticle delta)

end

def translateSmallResidues (y : P.SmallResidues) : P.SmallResidues :=
  fun g p => y g p + delta

end

def permuteActive {M } (π : P.Permutations M) (s : P.MemoryState M) : P.MemoryState M :=
  (s.1, P.act π s.2.1, s.2.2)

abbrev TransferChoice {M } (s : P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin M)) ×
    (A : (g : P.BigGroup) → Finset (Fin M)) ×
      ((g : P.BigGroup) → (i : {i : Fin M // i ∈ A g}) → Fin (s.2.2 g).card)

/-- Both endpoint permutations, pattern/free labels and canonical transfer choices. -/
abbrev EdgeChoice (A : Model F P J m) (s : P.MemoryState (J + F.ell)) :=
  P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
    Fin A.patternCount × P.Aux J × TransferChoice s

section
variable {M : ℕ}

def transferModeAccept {s : P.MemoryState M} (mode : TransferMode)
    (c : TransferChoice s)  :=
  match mode with
  | .all => True
  | .clean => ∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅
  | .dirty => ∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅

def storedMemory {g } (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) : P.Memory g :=
  (B.toList.map (fun i => (⟨a i, 0⟩)) : List (P.Particle g))

def retrievedIndices {s : P.MemoryState M} (c : TransferChoice s) (g)  := Finset.univ.image (c.2.2 g)

end

def edgeForward {n } (i : Fin n)  := i.val % 2 == 0

def edgeDelta (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (a) (u)  :=
  if forward then A.k * ν.D a u else -(A.k * ν.D a u)

def smallOmega (y : P.SmallResidues)  :=
  ∑ g : P.SmallGroup, (Finset.univ.filter (fun p => y g p = 0)).card

section
variable (F : FixedData)

def smallDamping (J : ℕ) (y : P.SmallResidues)  :=
  F.q ^ (((smallOmega y : ℝ) - (J + F.ell) * Fintype.card P.SmallGroup) / 2)

def smallTargetFactor  :=
  ∏ g : P.SmallGroup, P.V g.val ^ (-(F.ell : ℤ))

def freshBigFactor (n) (ν : Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell))  :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
    if ν.shared g.val i ∨ i ∈ prom g then 1 else tiltedMu F P n g.val (a g.val i)

end

/-- Retrievals refer only to old source indices; stores cannot be promoted here. -/
def rawEdgeValid (A) (ν : Pattern P J F.ell m) (forward)
    (u) (s t : P.MemoryState (J + F.ell)) (c)  :=
  let delta := edgeDelta A ν forward s.2.1 u
  P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
  ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
  t.1 = translateSmallResidues delta s.1 ∧
  ∀ g,
    (∀ i ∈ c.1 g, ¬ ν.shared g.val i ∧ ¬ (s.2.1 g.val i).val ∣ ν.D s.2.1 u) ∧
    (∀ i ∈ c.2.1 g, ¬ ν.shared g.val i) ∧
    Function.Injective (c.2.2 g) ∧
    (∀ i,
      let z := memoryEntry (s.2.2 g) (c.2.2 g i)
      z.1 = t.2.1 g.val i.val ∧ z.2 + delta = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u) ∧
    t.2.2 g = translateMemory delta
      (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g) + storedMemory (s.2.1 g.val) (c.1 g))

/-- Small endpoints stay physical; big endpoints use fresh/promoted birth weights. -/
def rawEdgeWeight (_A : Model F P J m) (n) (rho)
    (ν : Pattern P J F.ell m) (u)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s)  :=
  ν.auxMass u * freshBigFactor F n ν c.2.1 t.2.1 *
    (∏ g : P.BigGroup, P.V g.val ^ (-((c.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 *
    rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card +
      ∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card)

section
variable (A : Model F P J m)

def edgeChoiceCoefficient (n) (rho theta) (i : Fin n)
    (s t) (c : EdgeChoice A s)  :=
  let ss := permuteActive c.1 s
  let tt := permuteActive c.2.1 t
  let ν := A.pattern c.2.2.1
  let u := c.2.2.2.1
  let transfers := c.2.2.2.2
  let forward := edgeForward i
  let D := ν.D ss.2.1 u
  let z := ν.coefficient (P.restrictBig ss.2.1) (P.restrictBig tt.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig tt.2.1) (P.restrictBig ss.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta)
  rawEdgeWeight A n rho ν u ss tt transfers * (if forward then z else zr) *
    phase (theta * edgeDelta A ν forward ss.2.1 u)

def edgeChoiceValid (mode) {n } (i : Fin n)
    (s t) (c : EdgeChoice A s)  :=
  rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 ∧
  transferModeAccept mode c.2.2.2.2

end

def edgeSymmetryFactor (P : PrimeGroups) (M)  :=
  ((Fintype.card (P.Permutations M) : ℝ) ^ 2)⁻¹

section
variable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (mode : TransferMode)

def memoryEdgeKernel
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t)  :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0

def absoluteMemoryEdgeKernel (s t)  :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0

end

theorem edgeSymmetryFactor_nonneg (P) (M) :
    0 ≤ edgeSymmetryFactor P M := by
  unfold edgeSymmetryFactor
  positivity

theorem translateMemory_card (delta : ℤ) {g : P.Group} (z : P.Memory g) :
    (translateMemory delta z).card = z.card := Multiset.card_map _ _

theorem deleteMemoryIndices_card {g : P.Group} (z : P.Memory g)
    (B : Finset (Fin z.card)) :
    (deleteMemoryIndices z B).card = z.card - B.card := by
  simp [deleteMemoryIndices, Finset.card_sdiff_of_subset (Finset.subset_univ B)]

theorem storedMemory_card {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) : (storedMemory a B).card = B.card := by
  simp [storedMemory]

variable (A : Model F P J m)

theorem rawEdgeValid_memory_card (ν)
    (forward) (u) (s t)
    (c) (hc : rawEdgeValid A ν forward u s t c) (g) :
    (t.2.2 g).card = (s.2.2 g).card - (c.2.1 g).card + (c.1 g).card := by
  obtain ⟨_, _, _, _, _, hg⟩ := hc
  obtain ⟨_, _, hi, _, ht⟩ := hg g
  rw [ht, translateMemory_card, Multiset.card_add, deleteMemoryIndices_card,
    storedMemory_card, show (retrievedIndices c g).card = (c.2.1 g).card by simp [retrievedIndices, Finset.card_image_of_injective _ hi]]

variable (n : ℕ) (rho theta : ℝ) (i : Fin n)

/-- Every individual multiplier is dominated before the edge choices are summed. -/
theorem memoryEdgeKernel_norm_le (mode)
    (phi)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t) :
    ‖memoryEdgeKernel A n rho theta i mode phi s t‖ ≤
      absoluteMemoryEdgeKernel A n rho theta i mode s t := by
  simp only [memoryEdgeKernel, absoluteMemoryEdgeKernel, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P _)]
  apply mul_le_mul_of_nonneg_left _ (edgeSymmetryFactor_nonneg P _)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : edgeChoiceValid A mode i s t c
      · simp only [ite_eq_left hc, norm_mul]
        simpa  using mul_le_mul_of_nonneg_left (hphi s t c)
          (norm_nonneg (edgeChoiceCoefficient A n rho theta i s t c))
      · simp only [ite_eq_right hc, norm_zero, le_refl]

theorem memoryEdgeKernel_all
    (phi)
    (s t) :
    memoryEdgeKernel A n rho theta i .all phi s t =
      memoryEdgeKernel A n rho theta i .clean phi s t +
        memoryEdgeKernel A n rho theta i .dirty phi s t := by
  simp only [memoryEdgeKernel, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [edgeChoiceValid, transferModeAccept, and_true]
  grind
