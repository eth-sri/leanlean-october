module

public import Mathlib

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory unitInterval

-- The split and the quotient model have parallel definitions; the local notations below state the common shape of each pair
-- once. They refer to the section variables, hence the options.
set_option hygiene false
set_option quotPrecheck false

abbrev RAF.Polymer.Word (length : ℕ) := Fin (2 ^ length)
abbrev RAF.Polymer.Molecule (n : ℕ) := Σ k : Fin n, Word (k.val + 1)
abbrev RAF.Polymer.Reaction (n : ℕ) := Σ k : Fin n, Word (k.val + 1) × Fin k.val
def RAF.Catalysis (M R : Type*) := M → R → Prop

open RAF.Polymer

variable {n L : ℕ} (x u v : Molecule n) (r : Reaction n)

/-- The length of a word. -/
def RAF.Concrete.molLength := x.1.val + 1

open RAF.Concrete

variable (hL : 1 ≤ L) (hLn : L ≤ n)

include hL

theorem RAF.Concrete.moleculeOfCode_pow_eq : 2 ^ L = 2 ^ (L - 1 + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hL).symm

include hLn in
theorem RAF.Concrete.moleculeOfCode_index_lt : L - 1 < n := Nat.lt_of_lt_of_le (Nat.sub_lt hL (Nat.zero_lt_succ 0)) hLn

omit hL

/-- A word of length `L`, given by its binary code. -/
def RAF.Concrete.moleculeOfCode (x : Word L) : Molecule n := ⟨⟨_, moleculeOfCode_index_lt hL hLn⟩, x.cast (moleculeOfCode_pow_eq hL)⟩

def RAF.Concrete.concatCode : Word (molLength u + molLength v) := Fin.cast (pow_add ..).symm (finProdFinEquiv (u.2, v.2))

/-- Concatenation, with the left factor in the high bits. -/
def RAF.Concrete.concatMolecule (h : molLength u + molLength v ≤ n) : Molecule n :=
  moleculeOfCode (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right (molLength u) _)) h (concatCode u v)

abbrev OverlapCorrectedRAF.Source.moleculePrecedes := molLength u < molLength v ∨ molLength u = molLength v ∧ u.2.val ≤ v.2.val

def OverlapCorrectedRAF.Source.displayedConcat := u.2.val * 2 ^ molLength v + v.2.val

def RAF.Concrete.reactionProductLength := r.1.val + 1
def RAF.Concrete.reactionLeftLength := r.2.2.val + 1
def RAF.Concrete.reactionRightLength := r.1.val - r.2.2.val

theorem RAF.Concrete.reaction_length_add : reactionLeftLength r + reactionRightLength r = reactionProductLength r := by
  grind [reactionLeftLength, reactionRightLength, reactionProductLength]

theorem RAF.Concrete.reaction_left_pos : 1 ≤ reactionLeftLength r := Nat.succ_pos _
theorem RAF.Concrete.reaction_right_pos : 1 ≤ reactionRightLength r := Nat.sub_pos_of_lt r.2.2.2
theorem RAF.Concrete.reaction_product_le : reactionProductLength r ≤ n := r.1.2

theorem RAF.Concrete.reaction_pow_split : 2 ^ (r.1.val + 1) = 2 ^ reactionLeftLength r * 2 ^ reactionRightLength r := by
  rw [← pow_add, reaction_length_add]; rfl

def RAF.Concrete.splitCodes : Word (reactionLeftLength r) × Word (reactionRightLength r) :=
  finProdFinEquiv.symm (r.2.1.cast (reaction_pow_split r))

def RAF.Concrete.reactionLeft : Molecule n :=
  moleculeOfCode (reaction_left_pos r) (by linarith [reaction_product_le r, reaction_length_add r]) (splitCodes r).1

def RAF.Concrete.reactionRight : Molecule n :=
  moleculeOfCode (reaction_right_pos r) (by linarith [reaction_product_le r, reaction_length_add r]) (splitCodes r).2

def RAF.Concrete.reactionProduct : Molecule n := ⟨r.1, r.2.1⟩

theorem RAF.Concrete.molLength_reactionLeft : molLength (reactionLeft r) = reactionLeftLength r :=
  Nat.sub_add_cancel (reaction_left_pos r)

theorem RAF.Concrete.molLength_reactionRight : molLength (reactionRight r) = reactionRightLength r :=
  Nat.sub_add_cancel (reaction_right_pos r)

/-- A reversible reaction system with food. -/
structure RAF.Concrete.ReversibleCRS (M R : Type*) [DecidableEq M] where
  (lhs rhs : R → Finset M)
  food : Finset M

section
variable {M R : Type*} [DecidableEq M] (Q : ReversibleCRS M R) (C : RAF.Catalysis M R) (S : Finset R) (available : Finset M) (r : R)

def RAF.Concrete.RevEnabledLhs := Q.lhs r ⊆ available
def RAF.Concrete.RevEnabledRhs := Q.rhs r ⊆ available

instance RAF.Concrete.revEnabledLhsDecidable : Decidable (RevEnabledLhs Q available r) := by
  unfold RevEnabledLhs; infer_instance

instance RAF.Concrete.revEnabledRhsDecidable : Decidable (RevEnabledRhs Q available r) := by
  unfold RevEnabledRhs; infer_instance

def RAF.Concrete.revClosureStep := available ∪ S.biUnion fun r =>
  (if RevEnabledLhs Q available r then Q.rhs r else ∅) ∪ if RevEnabledRhs Q available r then Q.lhs r else ∅

/-- The molecules reached from the food after `k` rounds of the reactions in `S`. -/
def RAF.Concrete.revClosureAt : ℕ → Finset M
  | 0 => Q.food
  | k + 1 => revClosureStep Q S (revClosureAt k)

def RAF.Concrete.RevSeedReaction := Q.lhs r ⊆ Q.food ∨ Q.rhs r ⊆ Q.food

instance RAF.Concrete.revSeedReactionDecidable : Decidable (RevSeedReaction Q r) := by
  unfold RevSeedReaction; infer_instance

def RAF.Concrete.RevFoodGenerated := ∀ r ∈ S, ∃ k, Q.lhs r ∪ Q.rhs r ⊆ revClosureAt Q S k
def RAF.Concrete.RevReflexivelyAutocatalytic := ∀ r ∈ S, ∃ x k, x ∈ revClosureAt Q S k ∧ C x r

/-- A reversible, reflexively autocatalytic and food-generated set. -/
def RAF.Concrete.IsRevRAF := S.Nonempty ∧ RevFoodGenerated Q S ∧ RevReflexivelyAutocatalytic Q C S
end

section
variable {M R : Type*} [Fintype M] [DecidableEq M]

def RAFCriticalWindowQuantitative.fullClosure (Q : ReversibleCRS M R) S := revClosureAt Q S (Fintype.card M)

variable [DecidableEq R] (Q : ReversibleCRS M R) (S : Finset R)

/-- Sets of `k` reactions, each of which strictly enlarged the closure when it was added. -/
inductive RAFCriticalWindowQuantitative.ProductiveHistory : ℕ → Finset R → Prop
  | nil : ProductiveHistory 0 ∅
  | step : ProductiveHistory k T → s ∈ S → s ∉ T → revClosureStep Q {s} (fullClosure Q T) ≠ fullClosure Q T → ProductiveHistory (k + 1) (insert s T)
end

variable (n t : ℕ) (lambda : ℝ)

def RAF.Concrete.binaryFood : Finset (Molecule n) := {x | molLength x ≤ t}

/-- The split-position binary polymer network. -/
def RAF.Concrete.binaryPolymerCRS : ReversibleCRS (Molecule n) (Reaction n) where
  lhs r := {reactionLeft r, reactionRight r}
  rhs r := {reactionProduct r}
  food := binaryFood n t

abbrev RAF.Concrete.PolymerSeedReaction := {r // RevSeedReaction (binaryPolymerCRS n t) r}
abbrev RAF.Concrete.SeedCoord := Molecule n × PolymerSeedReaction n 2
abbrev RAF.Concrete.NonseedReaction := {r // ¬ RevSeedReaction (binaryPolymerCRS n 2) r}
abbrev RAF.Concrete.NonseedCoord := Molecule n × NonseedReaction n
abbrev RAF.Concrete.CatalysisSample := Set (SeedCoord n) × Set (NonseedCoord n)

def RAF.Concrete.rawCatalysisP := lambda * n / Fintype.card (Reaction n)

def RAF.Concrete.catalysisP : I := ⟨min 1 (max 0 (rawCatalysisP n lambda)), by exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩

/-- Independent catalysis with probability `catalysisP n lambda`. -/
def RAF.Concrete.uniformCatalysisMeasure : Measure (CatalysisSample n) :=
  (setBernoulli .univ (catalysisP n lambda)).prod (setBernoulli .univ (catalysisP n lambda))

abbrev HordijkSteelThreshold.InfiniteSplitEnvironment := List Bool → ℕ → Prop
abbrev HordijkSteelThreshold.SplitField := List Bool × ℕ → Prop

open Classical HordijkSteelThreshold OverlapCorrectedRAF.Source

/-- Pairs of factors, with one representative for each commuting pair. -/
abbrev OverlapCorrectedRAF.Source.RepositoryChannel := {uv : Molecule n × Molecule n // molLength uv.1 + molLength uv.2 ≤ n ∧
  (displayedConcat uv.1 uv.2 ≠ displayedConcat uv.2 uv.1 ∨ moleculePrecedes uv.1 uv.2)}

abbrev RAFReactionQuotient.OrderedChannel := {uv : Molecule n × Molecule n // molLength uv.1 + molLength uv.2 ≤ n}

/-- The quotient binary polymer network. -/
def OverlapCorrectedRAF.Source.repositoryCRS : ReversibleCRS (Molecule n) (RepositoryChannel n) where
  lhs r := {r.1.1, r.1.2}
  rhs r := {concatMolecule r.1.1 r.1.2 r.2.1}
  food := binaryFood n t

variable {n} (m : ℕ) (p : I) (L : ℕ) (field : InfiniteSplitEnvironment)

def RAF.Concrete.catalysisOf (ω : CatalysisSample n) : Catalysis (Molecule n) (Reaction n) := fun x r =>
  if h : RevSeedReaction (binaryPolymerCRS n 2) r then (x, ⟨r, h⟩) ∈ ω.1 else (x, ⟨r, h⟩) ∈ ω.2

/-- the molecules generated by the reactions in `S` -/
local notation "reached" Q:max S => ({x | ∃ k, x ∈ revClosureAt (Q n L) S k} : Finset (Molecule n))
def HordijkSteelThreshold.temporaryReactionClosure S := reached binaryPolymerCRS S

theorem RAFReactionQuotient.precedes_total (u v : Molecule n) : moleculePrecedes u v ∨ moleculePrecedes v u := by grind

def RAFReactionQuotient.canonical (r : OrderedChannel n) : RepositoryChannel n :=
  if h : displayedConcat r.val.1 r.val.2 ≠ displayedConcat r.val.2 r.val.1 ∨ moleculePrecedes r.val.1 r.val.2 then
    ⟨r.val, r.property, h⟩
  else
    ⟨(r.val.2, r.val.1), (Nat.add_comm (molLength r.val.2) (molLength r.val.1)).le.trans r.property,
      .inr ((precedes_total r.val.1 r.val.2).resolve_left fun hp => h (.inr hp))⟩

def RAFReactionQuotient.splitToOrdered (r : Reaction n) : OrderedChannel n :=
  ⟨(reactionLeft r, reactionRight r), by
    simp only [molLength_reactionLeft, molLength_reactionRight, reaction_length_add]
    exact Nat.succ_le_of_lt r.1.isLt⟩

def RAFReactionQuotient.splitToQuotient (r : Reaction n) := canonical (splitToOrdered r)

variable (n)

def RAF.Concrete.HasRAFEvent := {ω | ∃ S, IsRevRAF (binaryPolymerCRS n 2) (catalysisOf ω) S}

def HordijkSteelThreshold.ambientCoordLaw : Measure Prop := toNNReal p • .dirac True + toNNReal (σ p) • .dirac False

def HordijkSteelThreshold.molecularContourConstant := 2 * 7 ^ 64 * 81

/-- Words generated from all words of length at most `L` through open splits. -/
inductive HordijkSteelThreshold.InfiniteReversibleGenerated : List Bool → Prop
  | food : w ≠ [] → w.length ≤ L → InfiniteReversibleGenerated w
  | ligate : InfiniteReversibleGenerated a → InfiniteReversibleGenerated b → field (a ++ b) a.length → InfiniteReversibleGenerated (a ++ b)
  | left : a ≠ [] → b ≠ [] → InfiniteReversibleGenerated (a ++ b) → field (a ++ b) a.length → InfiniteReversibleGenerated a
  | right : a ≠ [] → b ≠ [] → InfiniteReversibleGenerated (a ++ b) → field (a ++ b) a.length → InfiniteReversibleGenerated b

def HordijkSteelThreshold.ReversibleUnbounded := ∀ K, ∃ w, K < w.length ∧ InfiniteReversibleGenerated L field w

def HordijkSteelThreshold.currySplitField (ω : List Bool × ℕ → Prop) : InfiniteSplitEnvironment := fun w k => ω (w, k)

theorem HordijkSteelThreshold.measurable_currySplitField : Measurable currySplitField := (MeasurableEquiv.curry ..).measurable

/-- Independent marks with openness `p` on all pairs of a word and a position. -/
def HordijkSteelThreshold.infiniteSplitPi := Measure.infinitePi fun _ : List Bool × ℕ => ambientCoordLaw p

def HordijkSteelThreshold.infiniteStaticMeasure := (infiniteSplitPi p).map currySplitField

/-- The split-model survival probability. -/
def HordijkSteelThreshold.staticSurvival := infiniteStaticMeasure p {field | ReversibleUnbounded 2 field}

def HordijkSteelThreshold.nearFullPoolSize := (m - 1) * (Fintype.card (Molecule n) / m)

universe u_3
def RAFEmergenceApprox.Generic.colLaw (X : Type u_3) [Fintype X] (p : I) := Measure.pi fun _ : X => ambientCoordLaw p
def RAFEmergenceApprox.Generic.law {X R : Type*} [Fintype X] [Fintype R] (p : R → I) : Measure (R → X → Prop) := .pi fun r => colLaw X (p r)

/-- Identifies the two positions of a commuting split. -/
def RAFReactionQuotient.canonicalIndex (z : List Bool × ℕ) :=
  if 0 < z.2 ∧ z.2 < z.1.length ∧ z.1.length - z.2 < z.2 ∧
      z.1.take z.2 ++ z.1.drop z.2 = z.1.drop z.2 ++ z.1.take z.2 then (z.1, z.1.length - z.2) else z

def RAFReactionQuotient.quotientField (ω : SplitField) : InfiniteSplitEnvironment := fun w k => ω (canonicalIndex (w, k))

/-- The quotient-model survival probability. -/
def RAFReactionQuotient.quotientSurvival := infiniteSplitPi p {ω | ReversibleUnbounded 2 (quotientField ω)}

def RAFReactionQuotient.quotientClosure S := reached repositoryCRS S

def RAFReactionQuotient.quotientCatalyticLaw := RAFEmergenceApprox.Generic.law (X := Molecule n) fun _ : RepositoryChannel n => p

def RAFReactionQuotient.quotientRAFEvent := {ω : RepositoryChannel n → Molecule n → Prop | ∃ S, IsRevRAF (repositoryCRS n 2) (fun x j => ω j x) S}

def RAFReactionQuotient.quotientRAFProbability := quotientCatalyticLaw n p (quotientRAFEvent n)

def RAFReactionQuotient.criticalOpenness (hlambda : 0 < lambda) : I :=
  ⟨1 - Real.exp (-lambda), by exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-lambda)]⟩⟩

namespace RAFCriticalWindowQuantitative
open RAFReactionQuotient

variable (t c ε : ℚ) (m r k : ℕ)

def geometricTest := 0 < r ∧ c * t ^ r ≤ ε
instance : Decidable (geometricTest t c ε r) := inferInstanceAs (Decidable (_ ∧ _))

variable (ht0 : 0 ≤ t) (ht1 : t < 1) (hε : 0 < ε)

include ht0 ht1 hε in
theorem geometricTest_exists : ∃ r, geometricTest t c ε r :=
  ((Filter.eventually_gt_atTop 0).and (((tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul c).eventually_le_const
    (by simpa))).exists

def geometricIndex := Nat.find (geometricTest_exists t c ε ht0 ht1 hε)

def seedTest := 0 < k ∧ molecularContourConstant * (1 - t ^ 2) ^ k * (m * (m + 1) + 1) ≤ 1
instance : Decidable (seedTest t m k) := inferInstanceAs (Decidable (_ ∧ _))

variable (n m : ℕ) (a : I) (K : ℕ) (p q : ℚ) (h0 : 0 ≤ q) (hq : 0 < q) (hq1 : q ≤ 1) (L : ℕ) (ε : ℚ) (hε : 0 < ε)

def rationalParameter : I := ⟨q, by constructor <;> exact_mod_cast ‹_›⟩

include hq hq1

theorem seedTest_exists : ∃ k, seedTest q L k := by
  simpa [seedTest, geometricTest, mul_right_comm] using
    geometricTest_exists (1 - q ^ 2) (molecularContourConstant * (L * (L + 1) + 1)) 1 (by nlinarith) (by nlinarith) one_pos

/-- The seed length making the contour budget at most `1 / (m (m + 1) + 1)`. -/
def seedIndex := Nat.find (seedTest_exists q hq hq1 L)

theorem repair_ratio : 0 ≤ 1 - q ^ (L + 1) ∧ 1 - q ^ (L + 1) < 1 := by grind [pow_le_one₀, pow_pos]

theorem rationalHalf_le_one : q / 2 ≤ 1 := (div_le_self hq.le one_le_two).trans hq1

omit hq1 in
theorem rationalHalf_pos : 0 < q / 2 := div_pos hq zero_lt_two

def precisionIndex := ⌈4 / ε⌉₊ + 2

def recordIndex := geometricIndex _ (2 ^ (L + 1)) (ε / 4) (repair_ratio q hq hq1 L).1 (repair_ratio q hq hq1 L).2 (by positivity)

def recordCap : ℕ → ℕ := Nat.rec 2 fun _ cap => 2 * cap + L

def rationalPool (k : ℕ) := 1 - (1 - p) ^ k

/-- the probability of a word longer than `K`, for the marks read through `f` -/
local notation "escaping" f => infiniteSplitPi a {ω | ∃ w, K < w.length ∧ InfiniteReversibleGenerated 2 (f ω) w}
def splitEscapeProbability := escaping currySplitField
def quotientEscapeProbability := escaping quotientField

/-- The exact probability of a finite event under independent marks of openness `q`. -/
def rationalEventProbability (J : Type*) [Fintype J] [DecidableEq J] (q : ℚ) (event : (J → Bool) → Bool) :=
  ∑ ω : J → Bool, if event ω then ∏ j, if ω j then q else 1 - q else 0

def computedClosure S := revClosureAt (binaryPolymerCRS n L) S (Fintype.card (Molecule n))

def splitEscapeBool (ω : Reaction n → Bool) := decide (∃ x ∈ computedClosure n 2 (Finset.univ.filter fun r => ω r), K < molLength x)
def quotientEscapeBool (ω : RepositoryChannel n → Bool) := splitEscapeBool n K fun r => ω (splitToQuotient r)
def splitSeedBool (ω : Reaction n → Bool) := decide (binaryFood n L ⊆ computedClosure n 2 (Finset.univ.filter fun r => ω r))
def quotientSeedBool (ω : RepositoryChannel n → Bool) := splitSeedBool n L fun r => ω (splitToQuotient r)

/-- the escape probability beyond `K + 2`, evaluated in the network of words of length at most `2 (K + 2)` -/
local notation "evaluated" J:max f => rationalEventProbability (J (2 * (K + 2))) q (f _ (K + 2))
def splitEscapeEval (K : ℕ) := evaluated Reaction splitEscapeBool
def quotientEscapeEval (K : ℕ) := evaluated RepositoryChannel quotientEscapeBool
def splitSeedEval (L : ℕ) (q : ℚ) := rationalEventProbability (Reaction n) q (splitSeedBool n L)
def quotientSeedEval (L : ℕ) (q : ℚ) := rationalEventProbability (RepositoryChannel n) q (quotientSeedBool n L)

def sparseWitnessCap := 2 * (2 ^ (r + 1) + 2)
def splitSparseCoefficient := (Fintype.card (Reaction (sparseWitnessCap r))).choose r
def quotientSparseCoefficient := (Fintype.card (RepositoryChannel (sparseWitnessCap r))).choose r

/-- the record cap for the seed length `10 * k (precisionIndex ε)` -/
local notation "capped" k => let L := 10 * k (precisionIndex ε); recordCap L (recordIndex q hq hq1 L ε hε)
def splitEvaluationCap := capped seedIndex q hq hq1
def quotientEvaluationCap :=
  let hhalf := rationalHalf_pos q hq
  let hhalf1 := rationalHalf_le_one q hq hq1
  capped seedIndex (q / 2) hhalf hhalf1

/-- the interval `[e - ε / 2, e]` for the escape probability `e` beyond the cap -/
local notation "certified" f:max cap => let e := f q (cap q hq hq1 ε hε - 2); (e - ε / 2, e)
def splitCertifiedInterval := certified splitEscapeEval splitEvaluationCap
def quotientCertifiedInterval := certified quotientEscapeEval quotientEvaluationCap

/-- the certified interval, extended by zero to `q = 0` -/
local notation "extended" f => if h : q = 0 then (0, 0) else f q (lt_of_le_of_ne h0 (Ne.symm h)) hq1 ε hε
def splitTotalInterval := extended splitCertifiedInterval
def quotientTotalInterval := extended quotientCertifiedInterval

def splitCatalyticProbability := uniformCatalysisMeasure n (a * Fintype.card (Reaction n) / n) (HasRAFEvent n)

/-- the certified interval of a finite network with seed length `10 * k` and `s` seed marks -/
local notation "sourced" f:max k:max g:max s => (f n (10 * k) q - 1 / m, g (rationalPool p (Fintype.card (Molecule n))) K + Fintype.card (Molecule (K + 2)) * s * p)
def splitSourceInterval := sourced splitSeedEval (seedIndex q hq hq1 m) splitEscapeEval 36
def quotientSourceInterval :=
  let hh := rationalHalf_pos q hq
  let hh1 := rationalHalf_le_one q hq hq1
  sourced quotientSeedEval (seedIndex (q / 2) hh hh1 m) quotientEscapeEval 34

def rationalIntervalError (source profile : ℚ × ℚ) := max (source.2 - profile.1) (profile.2 - source.1)

/-- The guarantees for a survival profile `S` and its certified evaluation. -/
structure ProfileGuarantees (S : I → ENNReal) (escape : I → ℕ → ENNReal)
    (evaluate : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ ε : ℚ, 0 < ε → ℚ × ℚ)
    (cap : ∀ q : ℚ, 0 < q → q ≤ 1 → ∀ ε : ℚ, 0 < ε → ℕ) (coefficient : ℕ → ℕ) : Prop where
  enclosure : ∀ q hq hq1 ε hε,
    let v := evaluate q hq hq1 ε hε
    v.1 ≤ (S (rationalParameter q hq hq1)).toReal ∧ (S (rationalParameter q hq hq1)).toReal ≤ v.2 ∧ v.2 - v.1 < ε
  uniform_error : ∀ q hq hq1 ε hε a, rationalParameter q (le_of_lt hq) hq1 ≤ a →
    (escape a (cap q hq hq1 ε hε)).toReal ≤ (S a).toReal + ε / 2
  power_bound : ∀ a r, (S a).toReal ≤ coefficient r * a ^ r
  intensity_flatness : ∀ d ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ lam hlam, lam < δ → (S (criticalOpenness lam hlam)).toReal < ε * lam ^ d

/-- the comparison for one model: `h` is the condition on `n`, `P` the RAF probability, `S` the survival profile, `A` and `T` the certified intervals -/
local notation "compared" h:max P:max S:max A:max T => ∀ n m K, h → 0 < m → ∀ p hp hp1 q hq hq1, 6 < nearFullPoolSize n m → q ≤ rationalPool p (nearFullPoolSize n m) →
  ∀ s hs hs1 ε hε, |(P n (rationalParameter p hp hp1)).toReal - (S (rationalParameter s hs hs1)).toReal| ≤ rationalIntervalError (A n m K p q hq hq1) (T s hs hs1 ε hε)

/-- The comparison of finite-network RAF probabilities with the survival profiles. -/
def SourceGuarantees := (compared (4 ≤ n) splitCatalyticProbability staticSurvival splitSourceInterval splitTotalInterval) ∧
  compared (0 < n) quotientRAFProbability quotientSurvival quotientSourceInterval quotientTotalInterval
