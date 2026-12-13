module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Erdos821.P4Probe.CancellationTasks
public import Erdos821.P4Probe.ProductMarginals

@[expose] public noncomputable section

namespace Erdos821.P4Probe

section
attribute [local instance] Classical.propDecidable

def rowPermutation (s M : ℕ) (π : Fin s → Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin s × Fin M) where
  toFun z := (z.1, π z.1 z.2)
  invFun z := (z.1, π z.1 |>.symm z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- Pure cardinality part of symmetric probe suppression. E is any nonnegative
energy attached to coordinate subsets, invariant under independent row
permutations. Resolve row-cardinality tuples; each class has product choose
counts, and requiring m probes plus ell omissions retains the genuine
Hoeffding fraction in each block row. The energy may couple all rows.
The genuine fraction identity/bound are in S34/Hoeffding.lean, not the
owned blueprint placeholders. All ANOVA/projection algebra is already proved
in P4Probe/Anova and ProjectionSelector; this task needs no label spaces. -/
def ProbeCountingTask : Prop :=
  ∀ (s J ell m : ℕ) (block : Finset <| Fin s)
    (E : Finset (Fin s × Fin (J + ell)) → ℝ),
    1 ≤ m → 1 ≤ ell → m ≤ J →
    (m + ell) * (m + ell - 1) ≤ J + ell →
    (∀ S, 0 ≤ E S) →
    (∀ (π : Fin s → Equiv.Perm (Fin <| J + ell)) S,
      E (S.map (rowPermutation s (J + ell) π).toEmbedding) = E S) →
    let tail := Finset.univ.filter fun z : Fin s × Fin (J + ell) => J ≤ z.2.val
    let I := Finset.univ.filter
      fun z : Fin s × Fin (J + ell) => z.1 ∈ block ∧ z.2.val < m
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
      if I ⊆ S ∧ Disjoint tail S then E S else 0) ≤
        (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card *
          ∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S

open Blueprint.Graph

/-- Verbatim task definition; the lead bridges by definitional equality. -/
def SymmetricProbeTask : Prop :=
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

section
variable (P : PrimeGroups)

@[simp] lemma analyticGroups_mass (g : P.Group) :
    Blueprint.Analytic.mass (analyticGroups P) g = P.V g := by
  simp [Blueprint.Analytic.mass, PrimeGroups.V, analyticGroups, one_div]

@[simp] lemma analyticGroups_big :
    (analyticGroups P).big = P.bigGroups := by
  change Finset.univ \ P.smallGroups = P.bigGroups
  ext g
  simp only [PrimeGroups.smallGroups, PrimeGroups.bigGroups,
    Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  simp

@[simp] lemma bigGroup_card :
    Fintype.card P.BigGroup = P.bigGroups.card := Fintype.card_subtype _ |>.trans rfl

end

lemma admissible_analytic (F : FixedData) (P : PrimeGroups) (x : ℝ)
    (hP : P.Admissible F x) (hint : intervalBigGroups P) :
    Blueprint.Analytic.Admissible (analyticGeometry F) x <| analyticGroups P := by
  unfold Blueprint.Analytic.Admissible
  dsimp only [analyticGroups, analyticGeometry, Blueprint.Analytic.PrimeGroups.big]
  have hbig : Finset.univ \ P.smallGroups = P.bigGroups := analyticGroups_big P
  rw [hbig]
  refine ⟨⟨hP.1, hP.2.1⟩, ⟨hP.2.2.1, hP.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro g
    change F.vMin ≤ (∑ p ∈ P.primes g, 1 / (p : ℝ)) ∧
      (∑ p ∈ P.primes g, 1 / (p : ℝ)) ≤ max F.vMin F.vMax
    simp only [one_div]
    exact ⟨hP.2.2.2.2.1 g |>.1,
      hP.2.2.2.2.1 g |>.2.trans <| le_max_right F.vMin F.vMax⟩
  · intro g p hp
    change (if g ∈ P.smallGroups then
      Real.exp (L x ^ F.a) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ F.b)
      else Real.exp (L x ^ F.c) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L x ^ F.d))
    have h := hP.2.2.2.2.2 g p hp
    have hsmall : g ∈ P.smallGroups ↔ P.big g = false := Finset.mem_filter.trans <| by simp
    simp_all
  · intro g hg
    have hb := Finset.mem_filter.mp hg |>.2
    exact hint ⟨g, hb⟩

lemma localComparison_of_estimate (F : FixedData) (m : ℕ) (A C₄ : ℝ)
    (hA : 0 < A) (hC₄ : 0 ≤ C₄) (hc : Blueprint.ComparisonEstimate) :
    ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ P : PrimeGroups, P.Admissible F x → intervalBigGroups P →
          ∀ ζ : ℝ, |ζ| ≤ L x ^ C₄ →
            LocalComparison P m ⌊L x ^ qexp⌋₊ (L x ^ (-hexp))
              (L x ^ (-ξexp)) ζ (L x ^ (-A)) := by
  obtain ⟨q, h, ξ, hq, hh, hξ, he⟩ := hc (analyticGeometry F) m A C₄ hA hC₄
  refine ⟨q, h, ξ, hq, hh, hξ, ?_⟩
  filter_upwards [he] with x hx
  intro P hP hint ζ hζ a b ha hb α f g
  exact hx (analyticGroups P) (admissible_analytic F P x hP hint) a b ha hb
    α ζ f g hζ

end

section
attribute [local instance] Classical.propDecidable
variable {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype <| α g]

abbrev RowSite (s M : ℕ) := Fin s × Fin M
abbrev FlatAlphabet (α : Fin s → Type) (M : ℕ) : RowSite s M → Type := fun z => α z.1
local instance rowSiteDecidableEq (s M : ℕ) : DecidableEq <| RowSite s M := Classical.decEq _

def flattenRows : ProbeSample α M ≃ ProductSample (FlatAlphabet α M) where
  toFun x := fun z => x z.1 z.2
  invFun x := fun g i => x (g, i)
  left_inv _ := rfl
  right_inv _ := rfl

section
variable (w : ∀ g, α g → ℝ)

def flatWeight : ∀ z : RowSite s M, FlatAlphabet α M z → ℝ :=
  fun z => w z.1

omit [(g : Fin s) → Fintype (α g)] in
lemma flatWeight_eq (x : ProbeSample α M) :
    productWeight (flatWeight w) (flattenRows x) = sampleWeight w x := by
  apply Fintype.prod_prod_type

lemma flatSqNorm_eq (f : ProbeSample α M → ℂ) :
    productSqNorm (flatWeight w) (fun x => f <| flattenRows.symm x) = sampleSqNorm w f := by
  unfold productSqNorm sampleSqNorm
  symm
  apply Fintype.sum_equiv flattenRows
  intro x
  rw [flatWeight_eq]
  rfl

end

omit [(g : Fin s) → Fintype (α g)] in
lemma flat_replace (I : Finset <| RowSite s M) (x y : ProbeSample α M) :
    flattenRows.symm (mixCoords I (flattenRows x) <| flattenRows y) = replaceCoords I x y := by
  funext g i
  by_cases hi : (g, i) ∈ I <;> simp [flattenRows, mixCoords, replaceCoords, hi]

variable (w : ∀ g, α g → ℝ)

lemma flat_average (I : Finset <| RowSite s M)
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) :
    productAverage (flatWeight w) I (fun y => f <| flattenRows.symm y) (flattenRows x) =
      averageCoords w I f x := by
  unfold productAverage averageCoords
  symm
  apply Fintype.sum_equiv flattenRows
  intro y
  simp only [flatWeight_eq, flat_replace]

variable (hsum : ∀ g, ∑ a, w g a = 1) (tail I : Finset <| RowSite s M) (f : ProbeSample α M → ℂ)
include hsum

lemma flat_fullProbe (x : ProbeSample α M) :
    productProbeProjection (flatWeight w) tail I (fun y => f <| flattenRows.symm y) (flattenRows x) =
      fullProbeComponent w tail I f x := by
  unfold productProbeProjection productFull fullProbeComponent
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union (flatWeight w) (hsum ·.1) U tail,
    Finset.union_comm U tail, flat_average]
  congr!

lemma flat_fullProbe_energy :
    sampleSqNorm w (fullProbeComponent w tail I f) =
      ∑ S ∈ (Finset.univ : Finset (RowSite s M)).powerset,
        if I ⊆ S ∧ Disjoint tail S then
          productSqNorm (flatWeight w)
            <| productAnova (flatWeight w) Finset.univ S fun y => f <| flattenRows.symm y else 0 := by
  rw [← flatSqNorm_eq, show (fun y => fullProbeComponent w tail I f <| flattenRows.symm y) =
      productProbeProjection (flatWeight w) tail I (fun y => f <| flattenRows.symm y) by
    funext y
    have h := flat_fullProbe w hsum tail I f <| flattenRows.symm y
    simpa only [Equiv.apply_symm_apply] using h.symm]
  convert productProbeProjection_energy (flatWeight w) (hsum ·.1) tail I
    fun y => f <| flattenRows.symm y using 1

end

section
attribute [local instance] Classical.propDecidable

/-- The remaining analytic-free row-symmetry fact: ANOVA component energy is
invariant under independent row permutations when the original vector is
symmetric. The row laws are identical at every coordinate. No positivity or
normalization is needed for this change-of-variables identity. -/
def RowAnovaInvariantTask : Prop :=
  ∀ (s M : ℕ) (α : Fin s → Type) [∀ g, Fintype <| α g]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ),
    (∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g <| π g i) = f x) →
    ∀ (π : Fin s → Equiv.Perm (Fin M)) (S : Finset <| RowSite s M),
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding) fun y => f <| flattenRows.symm y) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S fun y => f <| flattenRows.symm y)

set_option maxHeartbeats 1000000 in
/-- Exact bridge: all averaging/decomposition algebra and row-space transport
are proved. Only cardinality counting and row-permutation invariance remain. -/
theorem symmetricFullComponentTask_of_counting (hcount : ProbeCountingTask)
    (hinv : RowAnovaInvariantTask) : SymmetricFullComponentTask := by
  intro s J ell m α _ w block f hw hsum hm hell hmJ hM hsym
  let E := fun S =>
    productSqNorm (flatWeight w)
      <| productAnova (flatWeight w) Finset.univ S fun y => f <| flattenRows.symm y
  have hE : ∀ S, 0 ≤ E S := fun S =>
    productSqNorm_nonneg (flatWeight w) (fun z a => hw z.1 a) _
  have hEinv :=
    hinv s (J + ell) α w f hsym
  have hc := hcount s J ell m block E hm hell hmJ hM hE hEinv
  dsimp only at hc ⊢
  rw [flat_fullProbe_energy w hsum]
  have ht : (∑ S ∈ (Finset.univ : Finset (RowSite s <| J + ell)).powerset, E S) =
      sampleSqNorm w f := by
    rw [show (∑ S ∈ (Finset.univ : Finset (RowSite s <| J + ell)).powerset, E S) =
      productSqNorm (flatWeight w) (fun y => f <| flattenRows.symm y) from
        productAnova_energy (flatWeight w) (hsum ·.1) Finset.univ _, flatSqNorm_eq]
  rw [ht] at hc
  convert hc using 1; congr! 2

open Blueprint.Graph

def bigCoordinateAverage (P : PrimeGroups) (M : ℕ)
    (S : P.BigGroup → Finset (Fin M)) (f : P.BigLabels M → ℂ) (a : P.BigLabels M) : ℂ :=
  ∑ y, (P.idealMass y : ℂ) * f (fun g i => if i ∈ S g then y g i else a g i)

def patternSideCoordinates {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (g : P.BigGroup) : Finset <| Fin <| J + ell :=
  if block g = side then ν.changed g.val |>.image ν.slot else ∅

def onePatternFamily (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (ν : Pattern P J F.ell m) : Family F P J m where
  count := 1
  pattern := fun _ => ν

def idealFullPair {P : PrimeGroups} {M : ℕ} (K : P.BigLabels M → P.BigLabels M → ℂ)
    (f g : P.BigLabels M → ℂ) : ℂ :=
  ∑ a, ∑ b, (P.idealMass a : ℂ) * star (f a) * K a b * g b

def idealVectorNorm (P : PrimeGroups) (M : ℕ) (f : P.BigLabels M → ℂ) : ℝ :=
  Real.sqrt <| ∑ a, P.idealMass a * ‖f a‖ ^ 2

/-- Exact one-pattern conditional comparison bridge, before permutations.
The signed comparison has coefficient -sigma KA KB. Average the unused
source A coordinates and target B coordinates. Condition on all shared
first-J coordinates, whose positive product C changes frequency to theta*C
and contributes a unit Mellin factor. Identify selectedCellMass with the
analytic free-tuple cellMass by unused-coordinate integration; all required
side counts are positive and <=m. Apply LocalComparison, then weighted
Cauchy--Schwarz over shared labels. Generic marginal/CS helpers are already
proved in P4Probe; no projection/cardinality/symmetry proof is needed. -/
def PatternComparisonBridgeTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ)
    (c : ProbeChoice P m block),
    (∀ g, 0 < P.V g) → 0 ≤ ε → LocalComparison P m Q h ξ ζ ε →
    ∀ f g : P.BigLabels (J + F.ell) → ℂ,
    let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
    let sigma := (-1 : ℂ) ^ (∑ j, (ν.changed j).card)
    let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
    let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
    ‖idealFullPair (onePatternFamily F P J m ν |>.model 1 ζ |>.idealRaw θ) f g +
      sigma * idealFullPair (rawFamily F P J m |>.model 1 ζ |>.idealRaw θ) fA gB‖ ≤
      ε * idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g

section
variable (P : PrimeGroups) (M : ℕ)

abbrev BigSite := P.BigGroup × Fin M
abbrev BigAlphabet : BigSite P M → Type := fun z => P.Prime z.1.val

end

local instance bigSiteDecidableEq (P : PrimeGroups) (M : ℕ) : DecidableEq <| BigSite P M := Classical.decEq _

variable (P : PrimeGroups) (M : ℕ)

def flattenBig : P.BigLabels M ≃ ProductSample (BigAlphabet P M) where
  toFun a := fun z => a z.1 z.2
  invFun a := fun g i => a (g, i)
  left_inv _ := rfl
  right_inv _ := rfl

def bigFlatWeight : ∀ z : BigSite P M, BigAlphabet P M z → ℝ :=
  fun z p => P.mu z.1.val p

def bigFlatSet (S : P.BigGroup → Finset (Fin M)) : Finset <| BigSite P M :=
  Finset.univ.filter fun z => z.2 ∈ S z.1

lemma bigFlatWeight_eq (a : P.BigLabels M) :
    productWeight (bigFlatWeight P M) (flattenBig P M a) = P.idealMass a := by
  apply Fintype.prod_prod_type

lemma bigFlat_sqNorm (f : P.BigLabels M → ℂ) :
    productSqNorm (bigFlatWeight P M) (fun a => f <| flattenBig P M |>.symm a) =
      ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  unfold productSqNorm
  symm
  apply Fintype.sum_equiv <| flattenBig P M
  intro a
  rw [bigFlatWeight_eq]
  rfl

lemma bigFlat_average (S : P.BigGroup → Finset (Fin M))
    (f : P.BigLabels M → ℂ) (a : P.BigLabels M) :
    productAverage (bigFlatWeight P M) (bigFlatSet P M S)
      (fun y => f <| flattenBig P M |>.symm y) (flattenBig P M a) =
      bigCoordinateAverage P M S f a := by
  unfold productAverage bigCoordinateAverage
  symm
  apply Fintype.sum_equiv <| flattenBig P M
  intro y
  rw [bigFlatWeight_eq]
  have he : (fun g i => if i ∈ S g then y g i else a g i) =
      (flattenBig P M).symm (mixCoords (bigFlatSet P M S) (flattenBig P M a) <| flattenBig P M y) := by
    funext g i
    by_cases hi : i ∈ S g <;> simp [flattenBig, mixCoords, bigFlatSet, hi]
  grind

variable (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin M)) (f : P.BigLabels M → ℂ)
include hV

lemma bigCoordinateAverage_sqNorm_le :
    (∑ a, P.idealMass a * ‖bigCoordinateAverage P M S f a‖ ^ 2) ≤
      ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  have h := productAverage_sqNorm_le (bigFlatWeight P M)
    (fun z p => graph_mu_pos P z.1.val (hV z.1.val) p |>.le)
    (fun z => graph_mu_sum P z.1.val <| hV z.1.val) (bigFlatSet P M S)
    fun a => f <| flattenBig P M |>.symm a
  rw [bigFlat_sqNorm] at h
  have hf : productAverage (bigFlatWeight P M) (bigFlatSet P M S)
      (fun y => f <| flattenBig P M |>.symm y) =
      (fun y => bigCoordinateAverage P M S f <| flattenBig P M |>.symm y) := by
    funext y
    simpa only [Equiv.apply_symm_apply] using (bigFlat_average P M S f <| flattenBig P M |>.symm y)
  rw [hf, bigFlat_sqNorm] at h
  exact h

lemma bigCoordinateAverage_norm_le :
    idealVectorNorm P M (bigCoordinateAverage P M S f) ≤ idealVectorNorm P M f :=
  Real.sqrt_le_sqrt <| bigCoordinateAverage_sqNorm_le P M hV S f

end

section
open Blueprint.Graph

/-- The signed one-pattern pairing ignores its unused source-false and
target-true changed slots. Use freshMass = idealMass / sharedLabelMass on
compatible pairs, then source/target average duality for the relative
kernel. This is the finite marginal identity in the comparison bridge;
it assumes no analytic comparison estimate. -/
def PatternAveragingTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ)
    (c : ProbeChoice P m block),
    (∀ g, 0 < P.V g) → ∀ f g : P.BigLabels (J + F.ell) → ℂ,
    let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
    let K := onePatternFamily F P J m ν |>.model 1 ζ |>.idealRaw θ
    let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
    let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
    idealFullPair K f g = idealFullPair K fA gB

end
open Blueprint.Graph
attribute [local instance] Classical.propDecidable

lemma probeFamily_idealRaw_eq (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ)
    (a b : P.BigLabels <| J + F.ell) :
    (probeFamily F P J m hj block Q h ξ |>.model 1 ζ).idealRaw θ a b =
      (rawFamily F P J m |>.model 1 ζ).idealRaw θ a b +
      ∑ c : ProbeChoice P m block,
        (onePatternFamily F P J m (signedPattern hj block Q h ξ c) |>.model 1 ζ).idealRaw θ a b := by
  let term : Pattern P J F.ell m → ℂ := fun ν =>
    ∑ u : P.BigAux J, if ν.matchesBig a b then
      ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) * ν.coefficient a b u *
        imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u) else 0
  change (∑ v, term (probeFamily F P J m hj block Q h ξ |>.pattern v)) = _
  calc
    _ = ∑ c : Option (ProbeChoice P m block), term (match c with
        | none => rawPattern P J F.ell m
        | some c => signedPattern hj block Q h ξ c) := by
      apply Fintype.sum_equiv (Fintype.equivFin <| Option <| ProbeChoice P m block).symm
      intro v
      rfl
    _ = _ := by
      rw [Fintype.sum_option]
      change term (rawPattern P J F.ell m) + ∑ c, term (signedPattern hj block Q h ξ c) =
        (∑ _v : Fin 1, term (rawPattern P J F.ell m)) +
        ∑ c, ∑ _v : Fin 1, term (signedPattern hj block Q h ξ c)
      simp

section
variable {P : PrimeGroups} {M : ℕ}

lemma idealFullPair_add
    (K H : P.BigLabels M → P.BigLabels M → ℂ) (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => K a b + H a b) f g =
      idealFullPair K f g + idealFullPair H f g := by
  simp [idealFullPair, mul_add, add_mul, Finset.sum_add_distrib]

lemma idealFullPair_sum {ι : Type*} [Fintype ι]
    (K : ι → P.BigLabels M → P.BigLabels M → ℂ) (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => ∑ i, K i a b) f g =
      ∑ i, idealFullPair (K i) f g := by
  simp only [idealFullPair, Finset.mul_sum, Finset.sum_mul]
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm)
    Finset.sum_comm

end

section
variable (F : FixedData) (P : PrimeGroups) (J m : ℕ)

lemma rawFullPair_bound
    (hV : ∀ j, 0 < P.V j) (θ ζ : ℝ) (f g : P.BigLabels (J + F.ell) → ℂ) :
    ‖idealFullPair (rawFamily F P J m |>.model 1 ζ |>.idealRaw θ) f g‖ ≤
      idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g := by
  simpa [idealFullPair, idealVectorNorm] using
    rawModel_normBound F P J m hV θ ζ Finset.univ Finset.univ f g

lemma probeFamily_fullPair_eq
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ)
    (f g : P.BigLabels (J + F.ell) → ℂ) :
    idealFullPair (probeFamily F P J m hj block Q h ξ |>.model 1 ζ |>.idealRaw θ) f g =
      idealFullPair (rawFamily F P J m |>.model 1 ζ |>.idealRaw θ) f g +
      ∑ c : ProbeChoice P m block,
        idealFullPair (onePatternFamily F P J m
          (signedPattern hj block Q h ξ c) |>.model 1 ζ |>.idealRaw θ) f g := by
  have hk : (probeFamily F P J m hj block Q h ξ |>.model 1 ζ).idealRaw θ =
      fun a b => (rawFamily F P J m |>.model 1 ζ).idealRaw θ a b +
        ∑ c : ProbeChoice P m block, (onePatternFamily F P J m
          (signedPattern hj block Q h ξ c) |>.model 1 ζ).idealRaw θ a b := by
    funext a b
    exact probeFamily_idealRaw_eq F P J m hj block Q h ξ θ ζ a b
  rw [hk, idealFullPair_add, idealFullPair_sum]

end

lemma probeFamily_comparison_bound (hbridge : PatternComparisonBridgeTask)
    (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ)
    (hV : ∀ j, 0 < P.V j) (hε : 0 ≤ ε) (hLC : LocalComparison P m Q h ξ ζ ε)
    (f g : P.BigLabels (J + F.ell) → ℂ) :
    let R := rawFamily F P J m |>.model 1 ζ |>.idealRaw θ
    let correction := fun c : ProbeChoice P m block =>
      let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
      (-1 : ℂ) ^ (∑ j, (ν.changed j).card) * idealFullPair R
        (bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f)
        (bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g)
    ‖idealFullPair (probeFamily F P J m hj block Q h ξ |>.model 1 ζ |>.idealRaw θ) f g -
      idealFullPair R f g + ∑ c, correction c‖ ≤
      (Fintype.card <| ProbeChoice P m block : ℝ) * ε *
        idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g := by
  dsimp only
  rw [probeFamily_fullPair_eq]
  simp only [add_sub_cancel_left]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _c : ProbeChoice P m block,
        ε * idealVectorNorm P (J + F.ell) f * idealVectorNorm P (J + F.ell) g :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro c _
      exact hbridge F P J m hj block Q h ξ θ ζ ε c hV hε hLC f g
    _ = _ := by simp <;> ring

local instance (P : PrimeGroups) (M : ℕ) : DecidableEq <| BigSite P M := Classical.decEq _

section
variable (P : PrimeGroups) (M : ℕ) (S : P.BigGroup → Finset (Fin M))

lemma bigCoordinateAverage_star (f : P.BigLabels M → ℂ) :
    bigCoordinateAverage P M S (fun x => star <| f x) =
      fun x => star <| bigCoordinateAverage P M S f x := by
  funext x
  simp only [bigCoordinateAverage, star_sum, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

lemma bigCoordinateAverage_duality (f g : P.BigLabels M → ℂ) :
    (∑ a, (P.idealMass a : ℂ) * star (f a) * bigCoordinateAverage P M S g a) =
      ∑ a, (P.idealMass a : ℂ) * star (bigCoordinateAverage P M S f a) * g a := by
  let ff := fun x => f <| flattenBig P M |>.symm x
  let gg := fun x => g <| flattenBig P M |>.symm x
  have hl : (∑ a, (P.idealMass a : ℂ) * star (f a) * bigCoordinateAverage P M S g a) =
      ∑ x : ProductSample (BigAlphabet P M), (productWeight (bigFlatWeight P M) x : ℂ) *
        star (ff x) * productAverage (bigFlatWeight P M) (bigFlatSet P M S) gg x := by
    apply Fintype.sum_equiv <| flattenBig P M
    intro a
    rw [bigFlatWeight_eq, bigFlat_average]
    simp [ff]
  have hr : (∑ a, (P.idealMass a : ℂ) * star (bigCoordinateAverage P M S f a) * g a) =
      ∑ x : ProductSample (BigAlphabet P M), (productWeight (bigFlatWeight P M) x : ℂ) *
        star (productAverage (bigFlatWeight P M) (bigFlatSet P M S) ff x) * gg x := by
    apply Fintype.sum_equiv <| flattenBig P M
    intro a
    rw [bigFlatWeight_eq, bigFlat_average]
    simp [gg]
  rw [hl, hr]
  apply productAverage_duality

lemma idealFullPair_source_average (K : P.BigLabels M → P.BigLabels M → ℂ)
    (hK : ∀ b, bigCoordinateAverage P M S (K · b) = fun a => K a b)
    (f g : P.BigLabels M → ℂ) :
    idealFullPair K (bigCoordinateAverage P M S f) g = idealFullPair K f g := by
  unfold idealFullPair
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have h := bigCoordinateAverage_duality P M S f (K · b)
  rw [hK b] at h
  exact congrArg (· * g b) h.symm

lemma idealFullPair_target_average (H : P.BigLabels M → P.BigLabels M → ℂ)
    (hH : ∀ a, bigCoordinateAverage P M S (H a) = H a)
    (f g : P.BigLabels M → ℂ) :
    idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) f
      (bigCoordinateAverage P M S g) =
        idealFullPair (fun a b => (P.idealMass b : ℂ) * H a b) f g := by
  unfold idealFullPair
  apply Finset.sum_congr rfl
  intro a _
  have h := bigCoordinateAverage_duality P M S (fun b => star <| H a b) g
  rw [bigCoordinateAverage_star, hH a] at h
  simp only [star_star] at h
  simpa only [Finset.mul_sum, mul_assoc] using
    congrArg ((P.idealMass a : ℂ) * star (f a) * ·) h

end

section
variable {P : PrimeGroups} {M : ℕ}

section
variable {ι : Type*} (K : P.BigLabels M → P.BigLabels M → ℂ) (V : Finset ι) (c : ι → ℂ)

lemma idealFullPair_sum_source (f : ι → P.BigLabels M → ℂ) (g : P.BigLabels M → ℂ) :
    idealFullPair K (∑ i ∈ V, c i * f i ·) g =
      ∑ i ∈ V, star (c i) * idealFullPair K (f i) g := by
  unfold idealFullPair
  simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  let term := fun (a b : P.BigLabels M) (i : ι) =>
    (P.idealMass a : ℂ) * (star (f i a) * star (c i)) * K a b * g b
  change (∑ a, ∑ b, ∑ i ∈ V, term a b i) = _
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ :=
      Eq.trans Finset.sum_comm <| by
      grind

lemma idealFullPair_sum_target (f : P.BigLabels M → ℂ) (g : ι → P.BigLabels M → ℂ) :
    idealFullPair K f (∑ i ∈ V, c i * g i ·) =
      ∑ i ∈ V, c i * idealFullPair K f (g i) := by
  unfold idealFullPair
  simp only [Finset.mul_sum]
  let term := fun (a b : P.BigLabels M) (i : ι) =>
    (P.idealMass a : ℂ) * star (f a) * K a b * (c i * g i b)
  change (∑ a, ∑ b, ∑ i ∈ V, term a b i) = _
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ :=
      Eq.trans Finset.sum_comm <| by
      grind

end

lemma idealFullPair_sub_source
    (K : P.BigLabels M → P.BigLabels M → ℂ) (f h g : P.BigLabels M → ℂ) :
    idealFullPair K (fun a => f a - h a) g = idealFullPair K f g - idealFullPair K h g := by
  simp [idealFullPair, star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma idealFullPair_sum_both {ι κ : Type*}
    (K : P.BigLabels M → P.BigLabels M → ℂ) (V : Finset ι) (W : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ)
    (f : ι → P.BigLabels M → ℂ) (g : κ → P.BigLabels M → ℂ) :
    idealFullPair K (∑ i ∈ V, c i * f i ·) (∑ j ∈ W, d j * g j ·) =
      ∑ i ∈ V, ∑ j ∈ W, star (c i) * d j * idealFullPair K (f i) (g j) := by
  rw [idealFullPair_sum_source]
  apply Finset.sum_congr rfl
  intro i _
  rw [idealFullPair_sum_target, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma idealFullPair_sub_target
    (K : P.BigLabels M → P.BigLabels M → ℂ) (f g h : P.BigLabels M → ℂ) :
    idealFullPair K f (fun b => g b - h b) = idealFullPair K f g - idealFullPair K f h := by
  simp [idealFullPair, mul_sub, Finset.sum_sub_distrib]

end

section
variable (P : PrimeGroups) (J ell : ℕ)

def tailCoordinates : P.BigGroup → Finset (Fin <| J + ell) :=
  fun _ => Finset.univ.filter fun i => J ≤ i.val

lemma tailMix_prefix (a y : P.BigLabels <| J + ell) :
    (splitBigLabels P J ell fun g i =>
      if i ∈ tailCoordinates P J ell g then y g i else a g i).1 =
        (splitBigLabels P J ell a).1 := by
  funext g i
  simp [splitBigLabels, tailCoordinates, not_le_of_gt i.isLt]

lemma tailAverage_prefix_function
    (hV : ∀ g, 0 < P.V g) (F : P.BigLabels J → ℂ) :
    bigCoordinateAverage P (J + ell) (tailCoordinates P J ell)
      (fun a => F ((splitBigLabels P J ell a).1)) =
        fun a => F ((splitBigLabels P J ell a).1) := by
  funext a
  unfold bigCoordinateAverage
  simp_rw [tailMix_prefix]
  rw [← Finset.sum_mul, show (∑ y : P.BigLabels (J + ell), (P.idealMass y : ℂ)) = 1 by
    exact_mod_cast idealMass_sum P (J + ell) hV, one_mul]

variable (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (a b : P.BigLabels <| J + ell)

def rawPrefixDensity : ℂ :=
  if (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 then
    (P.idealMass ((splitBigLabels P J ell a).1) : ℂ)⁻¹ *
      imaginaryPower (prefixProduct ((splitBigLabels P J ell a).1)) ζ *
      phase (θ * prefixProduct ((splitBigLabels P J ell a).1))
  else 0

include hV in
lemma rawPrefixKernel_eq_targetMass :
    rawPrefixKernel P J ell θ ζ a b = (P.idealMass b : ℂ) * rawPrefixDensity P J ell θ ζ a b := by
  by_cases hp : (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1
  · have hμ : (P.idealMass ((splitBigLabels P J ell a).1) : ℂ) ≠ 0 := by
      exact_mod_cast (idealMass_pos P J hV ((splitBigLabels P J ell a).1)).ne'
    simp only [rawPrefixKernel, rawTransition, rawPrefixDensity, hp, ite_true]
    rw [idealMass_split P J ell b, ← hp]
    simp only [Complex.ofReal_mul]
    field_simp
  · simp [rawPrefixKernel, rawTransition, rawPrefixDensity, hp]

end

lemma rawFullPair_tail_average (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (f g : P.BigLabels (J + F.ell) → ℂ) :
    idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) f g =
      idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) f)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) g) := by
  rw [show ((rawFamily F P J m).model 1 ζ).idealRaw θ = rawPrefixKernel P J F.ell θ ζ by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b]
  have hs : ∀ b, bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell)
      (rawPrefixKernel P J F.ell θ ζ · b) = fun a => rawPrefixKernel P J F.ell θ ζ a b := by
    intro b
    simpa [rawPrefixKernel, rawTransition, mul_ite, ite_mul] using
      tailAverage_prefix_function P J F.ell hV fun p =>
        ((if p = (splitBigLabels P J F.ell b).1 then
          P.idealMass ((splitBigLabels P J F.ell b).2) else 0 : ℝ) : ℂ) *
          imaginaryPower (prefixProduct p) ζ * phase (θ * prefixProduct p)
  have ht : ∀ a, bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell)
      (rawPrefixDensity P J F.ell θ ζ a) = rawPrefixDensity P J F.ell θ ζ a := fun a => tailAverage_prefix_function P J F.ell hV fun p =>
      if (splitBigLabels P J F.ell a).1 = p then
        (P.idealMass ((splitBigLabels P J F.ell a).1) : ℂ)⁻¹ *
          imaginaryPower (prefixProduct ((splitBigLabels P J F.ell a).1)) ζ *
          phase (θ * prefixProduct ((splitBigLabels P J F.ell a).1)) else 0
  exact Eq.trans (idealFullPair_source_average P (J + F.ell) (tailCoordinates P J F.ell) _ hs f g).symm <| by
      rw [show rawPrefixKernel P J F.ell θ ζ =
          fun a b => (P.idealMass b : ℂ) * rawPrefixDensity P J F.ell θ ζ a b by
        funext a b
        exact rawPrefixKernel_eq_targetMass P J F.ell hV θ ζ a b]
      exact (idealFullPair_target_average P (J + F.ell) (tailCoordinates P J F.ell)
        _ ht _ g).symm

end Erdos821.P4Probe
