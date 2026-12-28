module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm

/-! Exact finite data and leaf contracts for §2 of Weighted dilation graphs.
Most theorem proofs are deferred; integrated proofs are audited in Audit.lean. -/

@[expose] public noncomputable section

open Filter

attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

section
variable (x : ℝ)

/-- §1 logarithmic scales. -/
def L  := Real.log x

def T  := Real.log (L x)

end

def phase (t : ℝ)  := Complex.exp (2 * Real.pi * t * Complex.I)

def imaginaryPower (n : ℕ) (ζ : ℝ)  := Complex.exp (ζ * Real.log n * Complex.I)

structure FixedData where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c₀ : ℝ
  C₀ : ℝ
  vMin : ℝ
  vMax : ℝ
  q : ℝ
  ell : ℕ
  a_pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  d_lt : d < (47 : ℝ) / 100
  c₀_pos : 0 < c₀
  C₀_pos : 0 < C₀
  vMin_pos : 0 < vMin
  vMax_pos : 0 < vMax
  q_pos : 0 < q
  q_lt : q < 1
  ell_pos : 1 ≤ ell

/-- def:prime-groups. Small and big groups are separated by a Boolean flag. -/
structure PrimeGroups where
  count : ℕ
  primes : Fin count → Finset ℕ
  big : Fin count → Bool
  prime : ∀ g p, p ∈ primes g → Nat.Prime p
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)

namespace PrimeGroups

variable (P : PrimeGroups)

abbrev Group := Fin P.count

abbrev Prime (g : P.Group) := {p : ℕ // p ∈ P.primes g}

def smallGroups : Finset P.Group := Finset.univ.filter (fun g => P.big g = false)

def bigGroups : Finset P.Group := Finset.univ.filter (fun g => P.big g = true)

def allPrimes  := Finset.univ.biUnion P.primes

section
variable (g : P.Group)

def V  := ∑ p ∈ P.primes g, (p : ℝ)⁻¹

def mu (p : P.Prime g)  := (P.V g * p.val)⁻¹

def omegaGroup (n)  := (P.primes g |>.filter fun p : ℕ => (p : ℤ) ∣ n).card

end

def omega (n)  := ∑ g, P.omegaGroup g n

def Admissible (F : FixedData) (x)  :=
  F.c₀ * T x ≤ P.smallGroups.card ∧
  P.smallGroups.card ≤ F.C₀ * T x ∧
  F.c₀ * T x ≤ P.bigGroups.card ∧
  P.bigGroups.card ≤ F.C₀ * T x ∧
  (∀ g, F.vMin ≤ P.V g ∧ P.V g ≤ F.vMax) ∧
  ∀ g p, p ∈ P.primes g →
    if P.big g then Real.exp (L x ^ F.c) ≤ p ∧
      p ≤ Real.exp (L x ^ F.d)
    else Real.exp (L x ^ F.a) ≤ p ∧
      p ≤ Real.exp (L x ^ F.b)

abbrev Labels (M) := (g : P.Group) → Fin M → P.Prime g

abbrev BigGroup := {g : P.Group // P.big g = true}

abbrev BigLabels (M) := (g : P.BigGroup) → Fin M → P.Prime g.val

abbrev Aux (J) := (g : P.Group) → Fin J → P.Prime g

abbrev BigAux (J) := (g : P.BigGroup) → Fin J → P.Prime g.val

abbrev Permutations (M) := P.Group → Equiv.Perm (Fin M)

abbrev BigPermutations (M) := P.BigGroup → Equiv.Perm (Fin M)

def restrictBig {M } (a : P.Labels M) : P.BigLabels M := fun g => a g.val

section
variable (M : ℕ)

def physical (n) (a : P.Labels M)  :=
  ∀ g, Function.Injective (a g) ∧ ∀ i, ((a g i).val : ℤ) ∣ n

def markMass  := ∏ g, P.V g ^ (-(M : ℤ))

end

variable {M : ℕ}

def idealMass (a : P.BigLabels M)  := ∏ g, ∏ i, P.mu g.val (a g i)

def act (π : P.Permutations M) (a : P.Labels M) : P.Labels M :=
  fun g i => a g (π g i)

def actBig (π : P.BigPermutations M) (a : P.BigLabels M) : P.BigLabels M :=
  fun g i => a g (π g i)

end PrimeGroups

/-- Patterns and coefficients; K has only big-label arguments. -/
structure Pattern (P : PrimeGroups) (J ell m : ℕ) where
  changed : P.Group → Finset (Fin J)
  small : ∀ g, P.big g = false → changed g = ∅
  bound : ∀ g, (changed g).card ≤ m
  coefficient : P.BigLabels (J + ell) → P.BigLabels (J + ell) → P.BigAux J → ℂ
  coefficient_aux_ext : ∀ a b u v,
    (∀ g i, i ∈ changed g.val → u g i = v g i) → coefficient a b u = coefficient a b v

namespace Pattern

variable {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)

def slot (_ν : Pattern P J ell m) (i : Fin J) : Fin (J + ell) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right J ell)⟩

section
variable (g : P.Group)

def shared (i)  :=
  ∃ j, ν.slot j = i ∧ j ∉ ν.changed g

def t  := ell + (ν.changed g).card

end

def D (a : P.Labels (J + ell)) (u : P.Aux J)  :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val

def DBig (a : P.BigLabels (J + ell)) (u : P.BigAux J)  :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then (u g i).val else (a g (ν.slot i)).val

def compatible (a b : P.Labels (J + ell))  :=
  ∀ g i, ν.shared g i → a g i = b g i

def matchesBig (a b : P.BigLabels (J + ell))  :=
  ∀ g i, ν.shared g.val i → a g i = b g i

def ban (a b : P.Labels (J + ell)) (u : P.Aux J)  :=
  ∀ g i, i ∈ ν.changed g → ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j

def auxMass (_ν : Pattern P J ell m) (u : P.Aux J)  := ∏ g, ∏ i, P.mu g (u g i)

def bigAuxMass (_ν : Pattern P J ell m) (u : P.BigAux J)  := ∏ g, ∏ i, P.mu g.val (u g i)

def freshMass (b : P.BigLabels (J + ell))  :=
  ∏ g, ∏ i, if ν.shared g.val i then 1 else P.mu g.val (b g i)

def physicalTargetMass  := ∏ g, P.V g ^ (-(ν.t g : ℤ))

end Pattern

/-- Finite family; supremum is a finite maximum including zero. -/
structure Model (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  patternCount : ℕ
  pattern : Fin patternCount → Pattern P J F.ell m
  k : ℤ
  zeta : ℝ

namespace Model

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

abbrev Labels (_A : Model F P J m) := P.Labels (J + F.ell)

abbrev BigLabels (_A : Model F P J m) := P.BigLabels (J + F.ell)

abbrev State := ℤ × A.Labels

section
variable (θ : ℝ) (a b : A.BigLabels)

/-- def:ideal-operator, before both symmetrizing projections. -/
def idealRaw  :=
  ∑ v, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
      (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
      phase (θ * (A.pattern v).DBig a u)
    else 0

def idealKernel  :=
  ((Fintype.card (P.BigPermutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.BigPermutations (J + F.ell), ∑ τ : P.BigPermutations (J + F.ell),
      A.idealRaw θ (P.actBig π a) (P.actBig τ b)

end

def damping (_A : Model F P J m) (n)  := F.q ^ (((P.omega n : ℝ) - (J + F.ell) * P.count) / 2)

section
variable (absolute : Bool) (z z' : A.State)

/-- def:physical-operator. Unused auxiliary coordinates integrate to one. -/
def physicalRaw  :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * (A.pattern v).D z.2 u then
        let c := (A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
          (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 : ℝ) * if absolute then (‖c‖ : ℂ) else c
      else 0
  else 0

def physicalKernel  :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      A.physicalRaw absolute (z.1, P.act π z.2) (z'.1, P.act τ z'.2)

end

def stateMass (z : A.State)  :=
  if P.physical (J + F.ell) z.1 z.2 then P.markMass (J + F.ell) else 0

def patternMass  := ∑ v, sSup (Set.range (fun (z : A.BigLabels × A.BigLabels × P.BigAux J) =>
  ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))

end Model

/-- Finite integer dyad: integer n satisfies X ≤ n < 2X exactly. -/
def dyad (X : ℝ)  := Finset.Ico ⌈X⌉ ⌈2 * X⌉

section
variable (x : ℝ)

def R  := ⌈ L x ^ ((52 : ℝ) / 100)⌉₊

def N  := 2 * R x

end

def kernelComp {α } (K H : α → α → ℂ) (a b)  := ∑' z, K a z * H z b

def kernelPower {α : Type*} (K : α → α → ℂ) : ℕ → α → α → ℂ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b => kernelComp K (kernelPower K n) a b

namespace Model

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

def adjointKernel (a b)  := star (A.physicalKernel false b a)

def rootMoment (r) (n)  :=
  (∑ a : A.Labels, ∑ b : A.Labels, A.stateMass (n, a) *
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) r (n, a) (n, b)).re

def averageMoment (x X)  :=
  ((dyad X).card : ℝ)⁻¹ * ∑ n ∈ dyad X, A.rootMoment (R x) n

end Model

namespace PrimeGroups

variable (P : PrimeGroups)

abbrev GroupPrime := {p : ℕ // p ∈ P.allPrimes}

abbrev Residues := (p : P.GroupPrime) → Fin p.val

variable (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)

def pathFactor (z)  :=
  ∏ p ∈ P.allPrimes, ∏ i : Fin (n + 1),
    if p ∈ active i then if (p : ℤ) ∣ z + h i then 1 else 0
    else if (p : ℤ) ∣ z + h i then q i else 1

def residuePathFactor (y : P.Residues)  :=
  ∏ p : P.GroupPrime, ∏ i : Fin (n + 1),
    if p.val ∈ active i then if (p.val : ℤ) ∣ (y p).val + h i then 1 else 0
    else if (p.val : ℤ) ∣ (y p).val + h i then q i else 1

def residueExpectation  :=
  (Fintype.card P.Residues : ℝ)⁻¹ * ∑ y : P.Residues, P.residuePathFactor n q h active y

end PrimeGroups

def visitQ (q) (n) (i : Fin (n + 1))  :=
  if i.val = 0 ∨ i.val = n then Real.sqrt q else q

/-- Dual finite-support formulation of the L² norm, valid also for countable states.
K already includes target integration. Positive masses are the inner-product measure. -/
def NormBound {α } (mass : α → ℝ) (K : α → α → ℂ) (C)  :=
  ∀ (s t : Finset α) (f g : α → ℂ),
    ‖∑ a ∈ s, ∑ b ∈ t, mass a * star (f a) * K a b * g b‖ ≤
      C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)

section
variable (F : FixedData)

/-- eq:lifespan-baseline and its tilted label weights. -/
def eta (n) (i)  := 1 - visitQ F.q n i

def baselinePrime (n p : ℕ)  :=
  1 - (p : ℝ)⁻¹ * ∑ i : Fin (n + 1), eta F n i

section
variable (P : PrimeGroups)

section
variable (n : ℕ)

def tiltedMu (g) (p : P.Prime g)  :=
  (P.V g * p.val * baselinePrime F n p.val)⁻¹

def bigBaseline  :=
  ∏ g ∈ P.bigGroups, ∏ p ∈ P.primes g, baselinePrime F n p

end

def omissionNumber (J)  :=
  Nat.choose (J + F.ell) F.ell ^ P.smallGroups.card

end

end

def memoryCutoff (x)  := ⌈ L x ^ 2 ⌉₊

namespace PrimeGroups

variable (P : PrimeGroups)

abbrev SmallGroup := {g : P.Group // P.big g = false}

instance primeNeZero (g : P.Group) (p : P.Prime g) : NeZero p.val :=
  ⟨(P.prime g p.val p.property).ne_zero⟩

abbrev SmallResidues := (g : P.SmallGroup) → (p : P.Prime g.val) → ZMod p.val

abbrev Particle (g) := (p : P.Prime g) × ZMod p.val

abbrev Memory (g) := Multiset (P.Particle g)

abbrev MemoryState (M) := P.SmallResidues × P.Labels M × ((g : P.BigGroup) → P.Memory g.val)

section
variable {M : ℕ}

def smallPhysical (y : P.SmallResidues) (a : P.Labels M)  :=
  ∀ g, Function.Injective (a g.val) ∧ ∀ i, y g (a g.val i) = 0

def memorySize (z : P.MemoryState M)  := ∑ g, (z.2.2 g).card

def memoryWeight (v : ℝ) (z : P.MemoryState M)  := v ^ P.memorySize z

end

variable (F : FixedData)

/-- Pushforward of λ^j/j! from ordered particles to their multiset.
The denominator keeps the index multiplicities of coincident particles. -/
def groupMemoryMass (n) (g) (z : P.Memory g)  :=
  (z.map (fun u => tiltedMu F P n g u.1)).prod /
    ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)

def memoryMass (J n) (z : P.MemoryState (J + F.ell))  :=
  if P.smallPhysical z.1 z.2.1 then
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)) *
      (∏ g : P.BigGroup, ∏ i, tiltedMu F P n g.val (z.2.1 g.val i)) *
      ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g)
  else 0

end PrimeGroups

section
variable {α : Type*}

/-- Absolute row and column sums used before Schur. Summability is explicit
because a nonsummable real `tsum` is zero. -/
def WeightedBounds (mass w : α → ℝ) (K : α → α → ℂ) (C)  :=
  (∀ a, Summable (fun b => ‖K a b‖ * w b) ∧
    ∑' b, ‖K a b‖ * w b ≤ C * w a) ∧
  ∀ b, Summable (fun a => mass a * ‖K a b‖ * w a) ∧
    ∑' a, mass a * ‖K a b‖ * w a ≤ C * mass b * w b

def projectKernel (keep : α → Prop) (K : α → α → ℂ) (a b)  :=
  if keep a ∧ keep b then K a b else 0

end

section
variable {a : ℕ}

section
variable (π : Finset (Finset (Fin a)))

/-- Birth collections are disjoint nonsingleton blocks of potential addresses. -/
def BirthCollection  :=
  (∀ B ∈ π, 2 ≤ B.card) ∧ (π : Set (Finset (Fin a))).Pairwise Disjoint

def birthRank  := ∑ B ∈ π, (B.card - 1)

def birthMobius  :=
  ∏ B ∈ π, (-1) ^ (B.card - 1) * (Nat.factorial (B.card - 1) : ℤ)

end

def birthEvent (performed) (value : Fin a → ℕ)
    (π : Finset (Finset (Fin a)))  :=
  ∀ B ∈ π, B ⊆ performed ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j

end

/-- eq:distinct-indicator. Unperformed addresses do not generate an equality constraint. -/
abbrev distinct_birth_expansion_statement  :=
  ∀ (a : ℕ) (performed : Finset (Fin a)) (value : Fin a → ℕ),
    (if Set.InjOn value performed then 1 else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent performed value π then birthMobius π else 0

/-- The same rho/v choice is used by absolute, rare and clean memory estimates. -/
structure MemoryParameters (F : FixedData) where
  rho : ℝ
  v : ℝ
  rho_pos : 0 < rho
  rho_lt : rho < 1
  rho_q : Real.sqrt F.q < rho ^ (2 : ℕ)
  v_gt : 1 < v
  damping : ∀ q' : ℝ, q' = F.q ∨ q' = Real.sqrt F.q →
    q' / rho ^ (2 : ℕ) + 2 * max 1 F.vMax * (1 - q') / (rho * v) < 1

abbrev memory_parameters_exist_statement  :=
  ∀ F,
    Nonempty (MemoryParameters F)

/-- thm:transference specialized to the positive mark length used in §§3–6. -/
abbrev local_transference_statement  :=
  ∀ (F : FixedData) (E : ℝ) (_ : 0 < E),
    ∃ Eid : ℝ, 0 < Eid ∧ ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀,
      ∀ (C₂ γ : ℝ), 0 < γ → ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups),
        P.Admissible F x → ∀ A : Model F P J m,
        A.patternMass ≤ L x ^ C₁ → 0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
        (∀ θ : ℝ, NormBound P.idealMass (A.idealKernel θ) (L x ^ (-Eid))) →
        ∀ X : ℝ, x ^ γ ≤ X → X ≤ x ^ γ⁻¹ →
          A.averageMoment x X ≤ L x ^ (-E * N x)

/-- lem:transference-crt. Its relative bound also forces both models to vanish
when the active congruences are incompatible. Offsets may be arbitrary. -/
abbrev uniform_residue_replacement_statement  :=
  ∀ (F : FixedData) (J : ℕ) (A γ : ℝ)
    (_ : 0 < A) (_ : 0 < γ),
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups), P.Admissible F x →
      ∀ (h : Fin (N x + 1) → ℤ) (active : Fin (N x + 1) → Finset ℕ),
      (∀ i, active i ⊆ P.allPrimes ∧ (active i).card ≤ (J + F.ell) * P.count) →
      ∀ X : ℝ, x ^ γ ≤ X → X ≤ x ^ γ⁻¹ →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (N x) (visitQ F.q (N x)) h active z -
          P.residueExpectation (N x) (visitQ F.q (N x)) h active| ≤
        Real.exp (-A * N x * T x) *
          P.residueExpectation (N x) (visitQ F.q (N x)) h active
