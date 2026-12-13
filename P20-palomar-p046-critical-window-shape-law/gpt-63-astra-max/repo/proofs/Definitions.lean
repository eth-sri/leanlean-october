module

public import Mathlib

@[expose] public section

/-! The two channel spaces, their laws and executable algorithms. -/

open MeasureTheory ProbabilityTheory unitInterval

noncomputable section
namespace RAF

def Catalysis (M R : Type*) := M → R → Prop

namespace Polymer

abbrev Word (length : Nat) := Fin (2 ^ length)

variable (n : Nat)

/-- Positive-length words with a length cap; index zero is length one. -/
abbrev Molecule := Σ k : Fin n, Word (k.val + 1)

/-- Product and interior split position. -/
abbrev Reaction := Σ k : Fin n, Word (k.val + 1) × Fin k.val

end Polymer
open Polymer
namespace Concrete

section
variable {n L : Nat}

def molLength (x : Molecule n) := x.1.val + 1

variable (hL : 1 ≤ L) (hLn : L ≤ n) (x : Word L)
include hL hLn in
theorem moleculeOfCode_index_lt :
    L - 1 < n :=
  Nat.lt_of_lt_of_le (Nat.sub_lt hL (Nat.zero_lt_succ _)) hLn

include hL in
theorem moleculeOfCode_pow_eq :
    2 ^ L = 2 ^ (L - 1 + 1) :=
  congrArg (2 ^ ·) (Nat.sub_add_cancel hL).symm

def moleculeOfCode : Molecule n :=
  ⟨⟨_, moleculeOfCode_index_lt hL hLn⟩,
    Fin.cast (moleculeOfCode_pow_eq hL) x⟩

variable (u v : Molecule n)

def concatCode : Word (molLength u + molLength v) :=
  Fin.cast (pow_add ..).symm
    (finProdFinEquiv (u.2, v.2))

def concatMolecule
    (h : molLength u + molLength v ≤ n) : Molecule n :=
  moleculeOfCode (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _))
    (Nat.le_add_right (molLength u) _)) h (concatCode u v)

@[simp] theorem molLength_moleculeOfCode : molLength (moleculeOfCode hL hLn x) = L := by
  simp [molLength, moleculeOfCode]
  omega

variable (r : Reaction n)

def reactionProductLength := r.1.val + 1

def reactionLeftLength := r.2.2.val + 1

def reactionRightLength :=
  r.1.val - r.2.2.val

theorem reaction_length_add :
    reactionLeftLength r + reactionRightLength r = reactionProductLength r := by
  grind [reactionLeftLength,reactionRightLength,reactionProductLength]

theorem reaction_left_pos :
    1 ≤ reactionLeftLength r := Nat.succ_pos _

theorem reaction_right_pos :
    1 ≤ reactionRightLength r :=
  Nat.sub_pos_of_lt r.2.2.isLt

theorem reaction_product_le :
    reactionProductLength r ≤ n := r.1.isLt

theorem reaction_pow_split :
    2 ^ (r.1.val + 1) =
      2 ^ reactionLeftLength r * 2 ^ reactionRightLength r := by
  rw [← pow_add, reaction_length_add]; rfl

def splitCodes :
    Word (reactionLeftLength r) × Word (reactionRightLength r) :=
  finProdFinEquiv.symm
    (Fin.cast (reaction_pow_split r) r.2.1)

def reactionLeft : Molecule n :=
  moleculeOfCode (reaction_left_pos r)
    (by linarith [reaction_product_le r, reaction_length_add r]) (splitCodes r).1

def reactionRight : Molecule n :=
  moleculeOfCode (reaction_right_pos r)
    (by linarith [reaction_product_le r, reaction_length_add r]) (splitCodes r).2

def reactionProduct : Molecule n :=
  ⟨r.1, r.2.1⟩

@[simp] theorem molLength_reactionLeft :
    molLength (reactionLeft r) = reactionLeftLength r := molLength_moleculeOfCode ..

@[simp] theorem molLength_reactionRight :
    molLength (reactionRight r) = reactionRightLength r := molLength_moleculeOfCode ..

end

/-- Both directions use the same channel and catalysts. -/
structure ReversibleCRS (M R : Type*) [DecidableEq M] where
  (lhs rhs : R → Finset M)
  food : Finset M

section
variable {M R : Type*} [DecidableEq M] (Q : ReversibleCRS M R)
  (C : Catalysis M R) (S : Finset R) (available : Finset M) (r : R)

def RevEnabledLhs :=
  Q.lhs r ⊆ available

def RevEnabledRhs :=
  Q.rhs r ⊆ available

instance revEnabledLhsDecidable :
    Decidable (RevEnabledLhs Q available r) := by
  unfold RevEnabledLhs
  infer_instance

instance revEnabledRhsDecidable :
    Decidable (RevEnabledRhs Q available r) := by
  unfold RevEnabledRhs
  infer_instance

def revClosureStep :=
  available ∪ S.biUnion fun r =>
    (if RevEnabledLhs Q available r then Q.rhs r else ∅) ∪
    (if RevEnabledRhs Q available r then Q.lhs r else ∅)

def revClosureAt : Nat → Finset M
  | 0 => Q.food
  | k + 1 => revClosureStep Q S (revClosureAt k)

def RevSeedReaction :=
  Q.lhs r ⊆ Q.food ∨ Q.rhs r ⊆ Q.food

instance revSeedReactionDecidable :
    Decidable (RevSeedReaction Q r) := by
  unfold RevSeedReaction
  infer_instance

def RevFoodGenerated :=
  ∀ r ∈ S, ∃ k, Q.lhs r ∪ Q.rhs r ⊆ revClosureAt Q S k

def RevReflexivelyAutocatalytic :=
  ∀ r ∈ S, ∃ x k, x ∈ revClosureAt Q S k ∧ C x r

def IsRevRAF :=
  S.Nonempty ∧ RevFoodGenerated Q S ∧ RevReflexivelyAutocatalytic Q C S

end

variable (n t : Nat)

def binaryFood := Finset.univ.filter fun x : Molecule n => molLength x ≤ t

def binaryPolymerCRS : ReversibleCRS (Molecule n) (Reaction n) where
  lhs := fun r => {reactionLeft r, reactionRight r}
  rhs := fun r => {reactionProduct r}
  food := binaryFood n t

abbrev PolymerSeedReaction :=
  {r : Reaction n // RevSeedReaction (binaryPolymerCRS n t) r}

abbrev SeedCoord := Molecule n × PolymerSeedReaction n 2

abbrev NonseedReaction :=
  {r : Reaction n // ¬ RevSeedReaction (binaryPolymerCRS n 2) r}

abbrev NonseedCoord := Molecule n × NonseedReaction n

abbrev CatalysisSample := Set (SeedCoord n) × Set (NonseedCoord n)

variable (lambda : ℝ)

def rawCatalysisP :=
  lambda * n / Fintype.card (Reaction n)

def catalysisP : I :=
  ⟨min 1 (max 0 (rawCatalysisP n lambda)), by
    constructor
    · exact le_min (by norm_num) (le_max_left _ _)
    · exact min_le_left _ _⟩

/-- Independent catalyst marks, partitioned into seed and non-seed coordinates. -/
def uniformCatalysisMeasure : Measure (CatalysisSample n) :=
  (setBernoulli Set.univ (catalysisP n lambda)).prod
    (setBernoulli Set.univ (catalysisP n lambda))

def catalysisOf {n} (ω : CatalysisSample n) :
    Catalysis (Molecule n) (Reaction n) := fun x r =>
  if h : RevSeedReaction (binaryPolymerCRS n 2) r then
    (x, ⟨r, h⟩) ∈ ω.1
  else
    (x, ⟨r, h⟩) ∈ ω.2

def HasRAFEvent :=
  {ω | ∃ S,
    IsRevRAF (binaryPolymerCRS n 2) (catalysisOf ω) S}

end Concrete
end RAF

open RAF.Polymer RAF.Concrete
namespace HordijkSteelThreshold
open Classical

variable (p : I)

def ambientCoordLaw :=
  toNNReal p • Measure.dirac True + toNNReal (σ p) • Measure.dirac False

instance ambientCoordLaw_isProbability :
    IsProbabilityMeasure (ambientCoordLaw p) := by
  constructor
  simp [ambientCoordLaw]

abbrev InfiniteSplitEnvironment := List Bool → Nat → Prop

abbrev SplitField := (List Bool × ℕ) → Prop

def temporaryReactionClosure {N : ℕ} (L : ℕ) S :=
  Finset.univ.filter fun x => ∃ k, x ∈ revClosureAt (binaryPolymerCRS N L) S k

/-- Counting budget used by the executable cutoff. -/
def molecularContourConstant := 2 * 7 ^ 64 * 81

variable (L : ℕ) (field : InfiniteSplitEnvironment)

inductive InfiniteReversibleGenerated :
    List Bool → Prop
  | food : w ≠ [] → w.length ≤ L → InfiniteReversibleGenerated w
  | ligate : InfiniteReversibleGenerated u → InfiniteReversibleGenerated v →
      field (u ++ v) u.length → InfiniteReversibleGenerated (u ++ v)
  | left : u ≠ [] → v ≠ [] → InfiniteReversibleGenerated (u ++ v) →
      field (u ++ v) u.length → InfiniteReversibleGenerated u
  | right : u ≠ [] → v ≠ [] → InfiniteReversibleGenerated (u ++ v) →
      field (u ++ v) u.length → InfiniteReversibleGenerated v

def ReversibleUnbounded :=
  ∀ K, ∃ w, K < w.length ∧ InfiniteReversibleGenerated L field w

def currySplitField (ω : (List Bool × ℕ) → Prop) : InfiniteSplitEnvironment :=
  fun w k => ω (w,k)

theorem measurable_currySplitField : Measurable currySplitField :=
  by fun_prop [currySplitField]

variable (a : I)

def infiniteSplitPi :=
  Measure.infinitePi fun _ : List Bool × ℕ => ambientCoordLaw a

def infiniteStaticMeasure :=
  (infiniteSplitPi a).map currySplitField

instance infiniteSplitPi_probability : IsProbabilityMeasure (infiniteSplitPi a) := by
  unfold infiniteSplitPi
  infer_instance

def staticSurvival :=
  infiniteStaticMeasure a {field | ReversibleUnbounded 2 field}

def nearFullPoolSize (n m : ℕ) := (m-1)*(Fintype.card (Molecule n)/m)

end HordijkSteelThreshold
open HordijkSteelThreshold
namespace RAFEmergenceApprox.Generic
variable {X R : Type*} [Fintype X] [Fintype R] (q : R → I)

def colLaw (X : Type*) [Fintype X] (p : I) :=
  Measure.pi fun _ : X => ambientCoordLaw p

instance colLaw_probability : IsProbabilityMeasure (colLaw X p) := by
  unfold colLaw
  infer_instance

def law : Measure (R → X → Prop) :=
  Measure.pi fun r => colLaw X (q r)

instance law_probability : IsProbabilityMeasure (law (X := X) q) := by
  unfold law
  infer_instance

end RAFEmergenceApprox.Generic

namespace OverlapCorrectedRAF.Source

variable {n : Nat} (u v : Molecule n)

abbrev moleculePrecedes :=
  molLength u < molLength v ∨
    molLength u = molLength v ∧ u.2.val ≤ v.2.val

def displayedConcat :=
  u.2.val * 2 ^ molLength v + v.2.val

variable (n : Nat)

/-- Keep both orientations unless the words commute. -/
abbrev RepositoryChannel :=
  {uv : Molecule n × Molecule n //
    molLength uv.1 + molLength uv.2 ≤ n ∧
      (displayedConcat uv.1 uv.2 ≠ displayedConcat uv.2 uv.1 ∨
        moleculePrecedes uv.1 uv.2)}

def repositoryCRS (t : Nat) :
    ReversibleCRS (Molecule n) (RepositoryChannel n) where
  lhs := fun r => {r.1.1, r.1.2}
  rhs := fun r => {concatMolecule r.1.1 r.1.2 r.2.1}
  food := binaryFood n t

end OverlapCorrectedRAF.Source
open OverlapCorrectedRAF.Source
namespace RAFReactionQuotient
open Classical

def canonicalIndex (z : List Bool × ℕ) :=
  if 0 < z.2 ∧ z.2 < z.1.length ∧ z.1.length-z.2 < z.2 ∧
      z.1.take z.2 ++ z.1.drop z.2 = z.1.drop z.2 ++ z.1.take z.2 then
    (z.1,z.1.length-z.2)
  else z

def quotientField (ω : SplitField) : InfiniteSplitEnvironment :=
  fun w k => ω (canonicalIndex (w,k))

variable (n : ℕ)

abbrev OrderedChannel :=
  {uv : Molecule n × Molecule n // molLength uv.1 + molLength uv.2 ≤ n}

variable {n} (r : Reaction n)

theorem precedes_total (u v : Molecule n) :
    moleculePrecedes u v ∨ moleculePrecedes v u := by omega

def canonical (r : OrderedChannel n) : RepositoryChannel n :=
  if h : displayedConcat r.val.1 r.val.2 ≠ displayedConcat r.val.2 r.val.1 ∨
      moleculePrecedes r.val.1 r.val.2 then
    ⟨r.val, r.property, h⟩
  else
    ⟨(r.val.2, r.val.1), (Nat.add_comm (molLength r.val.2) (molLength r.val.1)).le.trans r.property,
      Or.inr ((precedes_total r.val.1 r.val.2).resolve_left fun hp => h (.inr hp))⟩

def splitToOrdered : OrderedChannel n :=
  ⟨(reactionLeft r, reactionRight r), by
    simp [reaction_length_add]
    exact Nat.succ_le_of_lt r.1.isLt⟩

def splitToQuotient :=
  canonical (splitToOrdered r)

variable (n) (p : I)


def quotientSurvival :=
  infiniteSplitPi p {ω | ReversibleUnbounded 2 (quotientField ω)}

def quotientClosure (L : ℕ) S :=
  Finset.univ.filter fun x => ∃ k, x ∈ revClosureAt (repositoryCRS n L) S k

def quotientCatalyticLaw :=
  RAFEmergenceApprox.Generic.law (X := Molecule n) (fun _ : RepositoryChannel n => p)

def quotientRAFEvent :=
  {ω : _ → _ → Prop | ∃ S, IsRevRAF (repositoryCRS n 2) (fun x j => ω j x) S}

def quotientRAFProbability :=
  quotientCatalyticLaw n p (quotientRAFEvent n)

def criticalOpenness (lambda : ℝ) (hlambda : 0 < lambda) : I :=
  ⟨1-Real.exp (-lambda), by
    constructor
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    · linarith [Real.exp_pos (-lambda)]⟩

end RAFReactionQuotient
end

namespace RAFCriticalWindowQuantitative
open RAFReactionQuotient Filter RAF.Polymer RAF.Concrete HordijkSteelThreshold OverlapCorrectedRAF.Source

section
variable {M R : Type*} [Fintype M] [DecidableEq M] [DecidableEq R]
  (Q : ReversibleCRS M R) (S : Finset R)

def fullClosure := revClosureAt Q S (Fintype.card M)

/-- Successive fresh channels that strictly enlarge the closure. -/
inductive ProductiveHistory : ℕ → Finset R → Prop
  | nil : ProductiveHistory 0 ∅
  | step : ProductiveHistory k T → r ∈ S → r ∉ T →
      revClosureStep Q {r} (fullClosure Q T) ≠ fullClosure Q T →
      ProductiveHistory (k+1) (insert r T)

end

variable (N L n m K : ℕ) (a : I) (p q : ℚ) (k : ℕ)
  (ω : Reaction N → Bool) (η : RepositoryChannel N → Bool)

def computedClosure S :=
  revClosureAt (binaryPolymerCRS N L) S (Fintype.card (Molecule N))

def rationalParameter (b : ℚ) (hb : 0 ≤ b) (hb1 : b ≤ 1) : I :=
  ⟨b, by constructor <;> exact_mod_cast ‹_›⟩

def rationalEventProbability (J : Type*) [Fintype J] [DecidableEq J] (q : ℚ)
    (event : _ → Bool) :=
  ∑ ω : J → Bool, if event ω then ∏ j, if ω j then q else 1-q else 0

noncomputable def splitEscapeProbability :=
  infiniteSplitPi a {ω | ∃ w, k < w.length ∧ InfiniteReversibleGenerated 2 (currySplitField ω) w}

noncomputable def quotientEscapeProbability :=
  infiniteSplitPi a {ω | ∃ w, k < w.length ∧ InfiniteReversibleGenerated 2 (quotientField ω) w}

def splitEscapeBool :=
  decide (∃ x ∈ computedClosure N 2 (Finset.univ.filter (ω ·)), k < molLength x)

def quotientEscapeBool :=
  splitEscapeBool N k (η <| splitToQuotient ·)

def splitEscapeEval :=
  rationalEventProbability (Reaction (2*(k+2))) q (splitEscapeBool _ (k+2))

def quotientEscapeEval :=
  rationalEventProbability (RepositoryChannel (2*(k+2))) q (quotientEscapeBool _ (k+2))

def splitSeedBool :=
  decide (binaryFood N L ⊆ computedClosure N 2 (Finset.univ.filter (ω ·)))

def quotientSeedBool :=
  splitSeedBool N L (η <| splitToQuotient ·)

def splitSeedEval :=
  rationalEventProbability (Reaction N) q (splitSeedBool N L)

def quotientSeedEval :=
  rationalEventProbability (RepositoryChannel N) q (quotientSeedBool N L)

def rationalPool := 1-(1-p)^k

variable (t c ε : ℚ) (r : ℕ)

def sparseWitnessCap := 2*(2^(r+1)+2)

def splitSparseCoefficient := (Fintype.card (Reaction (sparseWitnessCap r))).choose r

def quotientSparseCoefficient := (Fintype.card (RepositoryChannel (sparseWitnessCap r))).choose r

/-- Positive-index geometric tail test. -/
def geometricTest := 0 < r ∧ c*t^r ≤ ε

instance : Decidable (geometricTest t c ε r) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable (ht0 : 0 ≤ t) (ht1 : t < 1) (hε : 0 < ε)

include ht0 ht1 hε in
theorem geometricTest_exists :
    ∃ r, geometricTest t c ε r := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul c
  exact ((eventually_gt_atTop 0).and (h.eventually_le_const (by simpa))).exists

def geometricIndex :=
  Nat.find (geometricTest_exists t c ε ht0 ht1 hε)

variable (hq : 0 < q) (h0 : 0 ≤ q) (hq1 : q ≤ 1) (L : ℕ)

include hq hq1 in
theorem repair_ratio :
    0 ≤ 1-q^(L+1) ∧ 1-q^(L+1) < 1 :=
  by simp [pow_le_one₀ hq.le hq1]; positivity

section
variable (m k : ℕ)

def seedTest :=
  0 < k ∧ molecularContourConstant * (1 - q^2)^k *
    (m * (m+1) + 1) ≤ 1

instance : Decidable (seedTest q m k) :=
  inferInstanceAs (Decidable (_ ∧ _))

include hq hq1 in
theorem seedTest_exists :
    ∃ k, seedTest q m k := by
  obtain ⟨h,h'⟩ := repair_ratio q hq hq1 1
  simpa [seedTest,geometricTest,mul_right_comm] using
    geometricTest_exists _ (molecularContourConstant * (m*(m+1)+1)) 1 h h' one_pos

def seedIndex :=
  Nat.find (seedTest_exists q hq hq1 m)

end

/-- After each record, allow for doubling plus the length of the target. -/
def recordCap : ℕ → ℕ :=
  Nat.rec 2 (fun _ cap => 2*cap+L)

include hq in
theorem rationalHalf_pos : 0 < q/2 :=
  div_pos hq zero_lt_two

include hq hq1 in
theorem rationalHalf_le_one : q/2 ≤ 1 :=
  (div_le_self hq.le one_le_two).trans hq1

variable (ε : ℚ) (hε : 0 < ε)

def precisionIndex := ⌈4/ε⌉₊+2

def recordIndex :=
  geometricIndex (1-q^(L+1)) (2^(L+1)) (ε/4)
    (repair_ratio q hq hq1 L).1 (repair_ratio q hq hq1 L).2 (by positivity)

def splitEvaluationCap :=
  let L := 10*seedIndex q hq hq1 (precisionIndex ε)
  recordCap L (recordIndex q hq hq1 L ε hε)

def splitCertifiedInterval :=
  let e := splitEscapeEval q (splitEvaluationCap q hq hq1 ε hε-2)
  (e-ε/2,e)

def quotientEvaluationCap :=
  let hhalf := rationalHalf_pos q hq
  let hhalf1 := rationalHalf_le_one q hq hq1
  let L := 10*seedIndex (q/2) hhalf hhalf1 (precisionIndex ε)
  recordCap L (recordIndex q hq hq1 L ε hε)

def quotientCertifiedInterval :=
  let e := quotientEscapeEval q (quotientEvaluationCap q hq hq1 ε hε-2)
  (e-ε/2,e)

def splitTotalInterval :=
  if h : q = 0 then (0,0) else splitCertifiedInterval q (lt_of_le_of_ne h0 (Ne.symm h)) hq1 ε hε

def quotientTotalInterval :=
  if h : q = 0 then (0,0) else quotientCertifiedInterval q (lt_of_le_of_ne h0 (Ne.symm h)) hq1 ε hε

noncomputable def splitCatalyticProbability :=
  uniformCatalysisMeasure n (a*Fintype.card (Reaction n)/n) (HasRAFEvent n)

def splitSourceInterval :=
  (splitSeedEval n (10*seedIndex q hq hq1 m) q - 1/m,
    splitEscapeEval (rationalPool p (Fintype.card (Molecule n))) K +
      Fintype.card (Molecule (K+2))*36*p)

def quotientSourceInterval :=
  let hhalf := rationalHalf_pos q hq
  let hhalf1 := rationalHalf_le_one q hq hq1
  (quotientSeedEval n (10*seedIndex (q/2) hhalf hhalf1 m) q - 1/m,
    quotientEscapeEval (rationalPool p (Fintype.card (Molecule n))) K +
      Fintype.card (Molecule (K+2))*34*p)

def rationalIntervalError (source profile : ℚ × ℚ) :=
  max (source.2-profile.1) (profile.2-source.1)

structure ProfileGuarantees (S : I → ENNReal) (escape : I → ℕ → ENNReal)
    (evaluate : (q : ℚ) → 0 ≤ q → q ≤ 1 → (ε : ℚ) → 0 < ε → ℚ × ℚ)
    (cap : (q : ℚ) → 0 < q → q ≤ 1 → (ε : ℚ) → 0 < ε → ℕ)
    (coefficient : ℕ → ℕ) : Prop where
  enclosure : ∀ q hq hq1 ε hε,
    let v := evaluate q hq hq1 ε hε
    v.1 ≤ (S (rationalParameter q hq hq1)).toReal ∧
      (S (rationalParameter q hq hq1)).toReal ≤ v.2 ∧ v.2-v.1 < ε
  uniform_error : ∀ q hq hq1 ε hε a, rationalParameter q (le_of_lt hq) hq1 ≤ a →
    (escape a (cap q hq hq1 ε hε)).toReal ≤ (S a).toReal+ε/2
  power_bound : ∀ a r, (S a).toReal ≤ coefficient r*a^r
  intensity_flatness : ∀ d ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ lam hlam, lam < δ → (S (criticalOpenness lam hlam)).toReal < ε*lam^d

def SourceGuarantees :=
  (∀ n m K, 4 ≤ n → 0 < m →
    ∀ p hp hp1 q hq hq1, 6 < nearFullPoolSize n m →
    q ≤ rationalPool p (nearFullPoolSize n m) →
    ∀ s hs hs1 ε hε,
    |(splitCatalyticProbability n (rationalParameter p hp hp1)).toReal -
      (staticSurvival (rationalParameter s hs hs1)).toReal| ≤
      rationalIntervalError (splitSourceInterval n m K p q hq hq1)
        (splitTotalInterval s hs hs1 ε hε)) ∧
  (∀ n m K, 0 < n → 0 < m →
    ∀ p hp hp1 q hq hq1, 6 < nearFullPoolSize n m →
    q ≤ rationalPool p (nearFullPoolSize n m) →
    ∀ s hs hs1 ε hε,
    |(quotientRAFProbability n (rationalParameter p hp hp1)).toReal -
      (quotientSurvival (rationalParameter s hs hs1)).toReal| ≤
      rationalIntervalError (quotientSourceInterval n m K p q hq hq1)
        (quotientTotalInterval s hs hs1 ε hε))

end RAFCriticalWindowQuantitative
