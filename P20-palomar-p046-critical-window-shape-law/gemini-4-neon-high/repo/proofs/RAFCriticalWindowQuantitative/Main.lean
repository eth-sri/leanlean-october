module

public import proofs.RAFReactionQuotient.All

@[expose] public section

namespace RAFCriticalWindowQuantitative
open Classical Filter MeasureTheory ProbabilityTheory unitInterval
open HordijkSteelThreshold RAFReactionQuotient RAFEmergenceApprox.Generic RAF RAF.Polymer RAF.Concrete OverlapCorrectedRAF.Source
open scoped ENNReal Topology

/-! ### Executable definitions required by Challenge -/

def computedClosure (N L : ℕ) (S : Finset (Reaction N)) : Finset (Molecule N) :=
  revClosureAt (binaryPolymerCRS N L) S (Fintype.card (Molecule N))

def seedTest (b : ℚ) (m k : ℕ) : Prop :=
  0 < k ∧ (molecularContourConstant : ℚ) * (1 - b ^ 2) ^ k * ((m : ℚ) * (m + 1) + 1) ≤ 1

instance (b : ℚ) (m k : ℕ) : Decidable (seedTest b m k) := inferInstanceAs (Decidable (_ ∧ _))

private theorem rat_geom_exists {t c ε : ℚ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ c * t ^ r ≤ ε := by
  have hs : Tendsto (fun r => (c : ℝ) * (t : ℝ) ^ r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by exact_mod_cast ht0) (by exact_mod_cast ht1)).const_mul (c : ℝ)
  obtain ⟨r, hr, hv⟩ := ((eventually_ge_atTop 1).and (hs.eventually_lt_const (by exact_mod_cast hε : (0 : ℝ) < ε))).exists
  exact ⟨r, by omega, by exact_mod_cast hv.le⟩

theorem seedTest_exists (b : ℚ) (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) : ∃ k, seedTest b m k := by
  obtain ⟨k, hk, hv⟩ := rat_geom_exists (t := 1 - b ^ 2) (c := molecularContourConstant * (m * (m + 1) + 1)) (ε := 1)
    (by nlinarith) (by nlinarith) one_pos
  exact ⟨k, hk, by linarith⟩

def seedIndex (b : ℚ) (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) : ℕ :=
  Nat.find (seedTest_exists b hb hb1 m)

def rationalParameter (b : ℚ) (hb : 0 ≤ b) (hb1 : b ≤ 1) : I :=
  ⟨b, by constructor <;> exact_mod_cast ‹_›⟩

def rationalEventProbability (J : Type*) [Fintype J] [DecidableEq J] (q : ℚ)
    (event : (J → Bool) → Bool) : ℚ :=
  ∑ ω : J → Bool, if event ω then ∏ j, if ω j then q else 1 - q else 0

def recordCap (ell : ℕ) : ℕ → ℕ := Nat.rec 2 (fun _ cap => 2 * cap + ell)

noncomputable def splitEscapeProbability (a : I) (K : ℕ) : ENNReal :=
  infiniteSplitPi a {ω | ∃ w, K < w.length ∧ InfiniteReversibleGenerated 2 (currySplitField ω) w}

noncomputable def quotientEscapeProbability (a : I) (K : ℕ) : ENNReal :=
  infiniteSplitPi a {ω | ∃ w, K < w.length ∧ InfiniteReversibleGenerated 2 (quotientField ω) w}

def splitEscapeBool (N K : ℕ) (ω : Reaction N → Bool) : Bool :=
  decide (∃ x ∈ computedClosure N 2 (Finset.univ.filter (fun r => ω r)), K < molLength x)

def quotientEscapeBool (N K : ℕ) (ω : RepositoryChannel N → Bool) : Bool :=
  splitEscapeBool N K (fun r => ω (splitToQuotient r))

def splitEscapeEval (q : ℚ) (K : ℕ) : ℚ :=
  rationalEventProbability (Reaction (2 * (K + 2))) q (splitEscapeBool _ (K + 2))

def quotientEscapeEval (q : ℚ) (K : ℕ) : ℚ :=
  rationalEventProbability (RepositoryChannel (2 * (K + 2))) q (quotientEscapeBool _ (K + 2))

def splitSeedBool (N L : ℕ) (ω : Reaction N → Bool) : Bool :=
  decide (binaryFood N L ⊆ computedClosure N 2 (Finset.univ.filter (fun r => ω r)))

def quotientSeedBool (N L : ℕ) (ω : RepositoryChannel N → Bool) : Bool :=
  splitSeedBool N L (fun r => ω (splitToQuotient r))

def splitSeedEval (N L : ℕ) (q : ℚ) : ℚ :=
  rationalEventProbability (Reaction N) q (splitSeedBool N L)

def quotientSeedEval (N L : ℕ) (q : ℚ) : ℚ :=
  rationalEventProbability (RepositoryChannel N) q (quotientSeedBool N L)

def rationalPool (p : ℚ) (k : ℕ) : ℚ := 1 - (1 - p) ^ k

def sparseWitnessCap (r : ℕ) : ℕ := 2 * (2 ^ (r + 1) + 2)

def splitSparseCoefficient (r : ℕ) : ℕ := (Fintype.card (Reaction (sparseWitnessCap r))).choose r

def quotientSparseCoefficient (r : ℕ) : ℕ :=
  (Fintype.card (RepositoryChannel (sparseWitnessCap r))).choose r

def geometricTest (t c ε : ℚ) (r : ℕ) : Prop := 0 < r ∧ c * t ^ r ≤ ε

instance (t c ε : ℚ) (r : ℕ) : Decidable (geometricTest t c ε r) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem geometricTest_exists (t c ε : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ r, geometricTest t c ε r := rat_geom_exists ht0 ht1 hε

def geometricIndex (t c ε : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hε : 0 < ε) : ℕ :=
  Nat.find (geometricTest_exists t c ε ht0 ht1 hε)

theorem repair_ratio (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) (L : ℕ) :
    0 ≤ 1 - q ^ (L + 1) ∧ 1 - q ^ (L + 1) < 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ hq.le hq1), sub_lt_self _ (pow_pos hq _)⟩

theorem rationalHalf_pos (q : ℚ) (hq : 0 < q) : 0 < q / 2 := div_pos hq zero_lt_two

theorem rationalHalf_le_one (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) : q / 2 ≤ 1 :=
  (div_le_self hq.le one_le_two).trans hq1

def precisionIndex (ε : ℚ) : ℕ := ⌈4 / ε⌉₊ + 2

def recordIndex (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) (L : ℕ) (ε : ℚ) (hε : 0 < ε) : ℕ :=
  geometricIndex (1 - q ^ (L + 1)) (2 ^ (L + 1)) (ε / 4)
    (repair_ratio q hq hq1 L).1 (repair_ratio q hq hq1 L).2 (by positivity)

def splitEvaluationCap (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) (ε : ℚ) (hε : 0 < ε) : ℕ :=
  let L := 10 * seedIndex q hq hq1 (precisionIndex ε)
  recordCap L (recordIndex q hq hq1 L ε hε)

def splitCertifiedInterval (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) (ε : ℚ) (hε : 0 < ε) : ℚ × ℚ :=
  let e := splitEscapeEval q (splitEvaluationCap q hq hq1 ε hε - 2)
  (e - ε / 2, e)

def quotientEvaluationCap (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) (ε : ℚ) (hε : 0 < ε) : ℕ :=
  let hhalf : 0 < q / 2 := rationalHalf_pos q hq
  let hhalf1 : q / 2 ≤ 1 := rationalHalf_le_one q hq hq1
  let L := 10 * seedIndex (q / 2) hhalf hhalf1 (precisionIndex ε)
  recordCap L (recordIndex q hq hq1 L ε hε)

def quotientCertifiedInterval (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) (ε : ℚ) (hε : 0 < ε) : ℚ × ℚ :=
  let e := quotientEscapeEval q (quotientEvaluationCap q hq hq1 ε hε - 2)
  (e - ε / 2, e)

def splitTotalInterval (q : ℚ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ε : ℚ) (hε : 0 < ε) : ℚ × ℚ :=
  if h : q = 0 then (0, 0) else splitCertifiedInterval q (lt_of_le_of_ne hq (Ne.symm h)) hq1 ε hε

def quotientTotalInterval (q : ℚ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ε : ℚ) (hε : 0 < ε) : ℚ × ℚ :=
  if h : q = 0 then (0, 0) else quotientCertifiedInterval q (lt_of_le_of_ne hq (Ne.symm h)) hq1 ε hε

noncomputable def splitCatalyticProbability (n : ℕ) (p : I) : ENNReal :=
  uniformCatalysisMeasure n ((p : ℝ) * Fintype.card (Reaction n) / n) (HasRAFEvent n)

def splitSourceInterval (n m K : ℕ) (p q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) : ℚ × ℚ :=
  (splitSeedEval n (10 * seedIndex q hq hq1 m) q - 1 / m,
    splitEscapeEval (rationalPool p (Fintype.card (Molecule n))) K +
      (Fintype.card (Molecule (K + 2)) : ℚ) * 36 * p)

def quotientSourceInterval (n m K : ℕ) (p q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) : ℚ × ℚ :=
  let hh : 0 < q / 2 := rationalHalf_pos q hq
  let hh1 : q / 2 ≤ 1 := rationalHalf_le_one q hq hq1
  (quotientSeedEval n (10 * seedIndex (q / 2) hh hh1 m) q - 1 / m,
    quotientEscapeEval (rationalPool p (Fintype.card (Molecule n))) K +
      (Fintype.card (Molecule (K + 2)) : ℚ) * 34 * p)

def rationalIntervalError (source profile : ℚ × ℚ) : ℚ :=
  max (source.2 - profile.1) (profile.2 - source.1)

def fullClosure {M R : Type*} [Fintype M] [DecidableEq M]
    (Q : ReversibleCRS M R) (S : Finset R) : Finset M := revClosureAt Q S (Fintype.card M)

inductive ProductiveHistory {M R : Type*} [Fintype M] [DecidableEq M] [DecidableEq R]
    (Q : ReversibleCRS M R) (S : Finset R) : ℕ → Finset R → Prop
  | nil : ProductiveHistory Q S 0 ∅
  | step {k T r} : ProductiveHistory Q S k T → r ∈ S → r ∉ T →
      revClosureStep Q {r} (fullClosure Q T) ≠ fullClosure Q T →
      ProductiveHistory Q S (k + 1) (insert r T)

/-! ### Generic reversible closure stabilization, sparse bounds, and productive histories -/

private theorem closure_eq_fullClosure {M R : Type*} [Fintype M] [DecidableEq M]
    (Q : ReversibleCRS M R) (S : Finset R) : revClosure Q S = fullClosure Q S := by
  let B := Fintype.card M; let f := revClosureAt Q S
  have hlt {k} (h : f (k + 1) ≠ f k) : (f k).card < (f (k + 1)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, h.symm⟩)
  have hgs k : k ≤ (f k).card ∨ f (k + 1) = f k := by
    induction k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ k ih =>
      exact (Classical.em (f (k + 1) = f k)).elim (fun he => Or.inr (congrArg (revClosureStep Q S) he))
        fun he => Or.inl ((ih.resolve_right he).trans_lt (hlt he))
  have hst : f (B + 1) = f B :=
    (hgs B).elim (fun hg => by_contra fun hn => by have := (hlt hn).trans_le (Finset.card_le_univ _); omega) id
  have ha j : f (B + j) = f B := by
    induction j with | zero => rfl | succ j ih => rw [Nat.add_succ, show f (B + j + 1) = revClosureStep Q S (f (B + j)) from rfl, ih]; exact hst
  ext x; simp only [revClosure, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => if h : k ≤ B then revClosureAt_mono_stage Q S h hk
    else by change x ∈ f B; rw [← ha (k - B), show B + (k - B) = k by omega]; exact hk, fun hx => ⟨B, hx⟩⟩

/-! ### Effective bulk deficit & seed survival -/

theorem effective_static_bulk (b : ℚ) (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) (hm : 0 < m) :
    let k := seedIndex b hb hb1 m
    ∀ a : I, rationalParameter b hb.le hb1 ≤ a → ∀ N : ℕ, 0 < N →
      (Measure.pi fun _ : Reaction N => ambientCoordLaw a) {ω |
        m * (temporaryReactionClosure (10 * k) (Finset.univ.filter ω)).card <
          (m - 1) * Fintype.card (Molecule N)} ≤ (m : ENNReal)⁻¹ := by
  dsimp only
  let a0 := rationalParameter b hb.le hb1; let k := seedIndex b hb hb1 m
  let M : ENNReal := (m : ENNReal) * (m + 1); let η : ENNReal := M⁻¹
  have hspec := Nat.find_spec (seedTest_exists b hb hb1 m)
  have hcb_le : contourBudget a0 k * (M + 1) ≤ 1 := by
    have ha : (toNNReal a0 : ENNReal) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast a0.2.2)
    refine (ENNReal.toReal_le_toReal (by unfold contourBudget; finiteness) (by simp)).mp ?_
    rw [ENNReal.toReal_mul, contourBudget, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le ha (by simp), ENNReal.toReal_add (by finiteness) (by simp),
      ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]
    have hq := (Rat.cast_le (K := ℝ)).mpr hspec.2; push_cast at hq
    simpa [a0, k, seedIndex, rationalParameter] using hq
  have hdef : contourBudget a0 k / (1 - contourBudget a0 k) ≤ η :=
    ENNReal.div_le_of_le_mul (by
      rw [← ENNReal.div_eq_inv_mul]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
        (ENNReal.le_sub_of_add_le_right (by unfold contourBudget; finiteness) (by simpa [mul_add] using hcb_le)))
  intro a ha N hN
  let cl (ω : Reaction N → Prop) := (temporaryReactionClosure (10 * k) (Finset.univ.filter ω)).card
  let U := Fintype.card (Molecule N); let d := U / m + 1
  have hmono := product_decreasing_mono (fun _ : Reaction N => a0) (fun _ => a) (fun _ => ha)
    (fun ω => m * cl ω < (m - 1) * U) fun _ _ hxy hT =>
      (Nat.mul_le_mul_left m (Finset.card_le_card (revClosure_mono _
        fun _ hr => mem_uf (hxy _ (Finset.mem_filter.mp hr).2)))).trans_lt hT
  have hsub : {ω : Reaction N → Prop | m * cl ω < (m - 1) * U} ⊆ {ω | cl ω + d ≤ U} := fun ω hω => by
    have := Nat.div_mul_le_self U m; change m * cl ω < (m - 1) * U at hω; dsimp [d]; nlinarith [Nat.sub_add_cancel hm]
  have hratio : (U : ENNReal) * η / d ≤ (m : ENNReal) * η :=
    (ENNReal.div_le_div_right (mul_le_mul_left (show (U : ENNReal) ≤ (m : ENNReal) * d by exact_mod_cast (by
      have := (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (U / m)); dsimp [d]; nlinarith : U ≤ m * d)) η) _).trans_eq
      (by rw [mul_right_comm, ENNReal.mul_div_cancel_right (by positivity) (by simp)])
  have hk : 0 < k := hspec.1
  calc _ ≤ (Measure.pi fun _ : Reaction N => ambientCoordLaw a0) {ω | cl ω + d ≤ U} := hmono.trans (measure_mono hsub)
    _ ≤ contourBudget a0 k / (1 - contourBudget a0 k) +
          (U : ENNReal) * (contourBudget a0 k / (1 - contourBudget a0 k)) / d :=
        measure_temporaryClosure_deficit (w := 5 * k) (k := k) (by omega) (by omega) (by omega) hN a0 d (Nat.succ_pos _)
    _ ≤ η + (U : ENNReal) * η / d := by gcongr
    _ ≤ η + (m : ENNReal) * η := add_le_add le_rfl hratio
    _ = (m : ENNReal)⁻¹ := by
        rw [← one_add_mul, add_comm (1 : ENNReal), show η = (m : ENNReal)⁻¹ / (m + 1) by simp [η, M, div_eq_mul_inv, ENNReal.mul_inv]]
        exact ENNReal.mul_div_cancel (by simp) (by simp)

private theorem seed_mass_split {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    (cl : ℕ → Ω → Finset (Molecule N)) (P : Ω → Prop) (L m : ℕ)
    (htrans : ∀ ω, P ω → cl L ω ⊆ cl 2 ω) :
    μ {ω | P ω} ≤
      μ {ω | (m - 1) * Fintype.card (Molecule N) ≤ m * (cl 2 ω).card} +
      μ {ω | m * (cl L ω).card < (m - 1) * Fintype.card (Molecule N)} :=
  (measure_mono fun ω hseed => if hb : m * (cl L ω).card < (m - 1) * Fintype.card (Molecule N) then
    Or.inr hb else Or.inl ((Nat.le_of_not_gt hb).trans
      (Nat.mul_le_mul_left m (Finset.card_le_card (htrans ω hseed))))).trans (measure_union_le _ _)

private theorem rationalEventProbability_correct (J : Type*) [Fintype J] [DecidableEq J] (q : ℚ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (event : (J → Bool) → Bool) :
    ((Measure.pi (fun _ : J => ambientCoordLaw (rationalParameter q hq hq1)))
      {ω | event (fun j => decide (ω j))}).toReal = (rationalEventProbability J q event : ℝ) := by
  let a := rationalParameter q hq hq1
  let wt (P : Prop) : NNReal := if P then toNNReal a else toNNReal (σ a)
  let F : Finset (J → Prop) := Finset.univ.filter fun ω => event (fun j => decide (ω j))
  have hatom (P : Prop) : ambientCoordLaw a {P} = (wt P : ENNReal) := by
    by_cases hp : P <;> simp [ambientCoordLaw, wt, hp]
  have he : (Measure.pi fun _ : J => ambientCoordLaw a) {ω | event (fun j => decide (ω j))} =
      ((∑ ω ∈ F, ∏ j, wt (ω j) : NNReal) : ENNReal) := by
    rw [show {ω : J → Prop | event (fun j => decide (ω j))} = (F : Set _) by ext; simp [F], ← sum_measure_singleton]
    simp [Measure.pi_singleton, hatom, ENNReal.ofNNReal_finsetProd]
  rw [he]; simp only [ENNReal.coe_toReal, NNReal.coe_sum, F, Finset.sum_filter]
  rw [← (Equiv.piCongrRight fun _ : J => Equiv.propEquivBool.symm).sum_comp]
  simp [rationalEventProbability, Equiv.propEquivBool]
  refine Finset.sum_congr rfl fun ω _ => by
    cases hev : event ω
    · simp
    · simp only [ite_true]; push_cast
      exact Finset.prod_congr rfl fun j _ => by cases ω j <;> simp [wt, a, rationalParameter]

/-! ### Unified model bundle (enclosure, uniform error, sparse, flatness, source, productive history) -/

theorem model_bundle_of {J : ℕ → Type*} [∀ N, Fintype (J N)] [∀ N, DecidableEq (J N)]
    (Q : ∀ N, ℕ → ReversibleCRS (Molecule N) (J N))
    (aL aR aP : ∀ N, J N → Molecule N) (proj : ∀ N, Reaction N → J N)
    (coord : ∀ N, J N → List Bool × ℕ) (idx : List Bool × ℕ → List Bool × ℕ)
    (S : I → ENNReal) (Lcap : (q : ℚ) → 0 < q → q ≤ 1 → ℕ → ℕ) (c : ℕ) :
    let F (ω : SplitField) : InfiniteSplitEnvironment := fun w k => ω (idx (w, k))
    let ev q K := rationalEventProbability (J (2 * (K + 2))) q (fun ω => splitEscapeBool _ (K + 2) fun r => ω (proj _ r))
    let tot q hq hq1 ε hε : ℚ × ℚ := if h : q = 0 then (0, 0) else
      let hq' := lt_of_le_of_ne hq (Ne.symm h); let L := Lcap q hq' hq1 (precisionIndex ε)
      let e := ev q (recordCap L (recordIndex q hq' hq1 L ε hε) - 2); (e - ε / 2, e)
    (∀ N L, Q N L = { lhs := fun r => {aL N r, aR N r}, rhs := fun r => {aP N r}, food := binaryFood N L }) →
    (∀ N r, molLength (aL N r) + molLength (aR N r) = molLength (aP N r)) →
    (∀ N, Function.Injective (coord N)) → (∀ z, (idx z).1 = z.1) →
    (∀ B z, z ∈ splitPrefixCoordinates B → idx z ∈ splitPrefixCoordinates B) →
    (∀ N (r : Reaction N), idx (literalSplitCoordinate r) = coord N (proj N r)) →
    (∀ N L (ω : J N → Prop), revClosure (Q N L) (Finset.univ.filter ω) =
      temporaryReactionClosure L (Finset.univ.filter fun r => ω (proj N r))) →
    (∀ a, S a = infiniteSplitPi a {ω | ReversibleUnbounded 2 (F ω)}) →
    (∀ q hq hq1 m, 0 < m → ∀ a, rationalParameter q (le_of_lt hq) hq1 ≤ a → ∀ N, 0 < N →
      (Measure.pi fun _ : J N => ambientCoordLaw a)
        {ω | m * (revClosure (Q N (Lcap q hq hq1 m)) (Finset.univ.filter ω)).card <
          (m - 1) * Fintype.card (Molecule N)} ≤ (m : ENNReal)⁻¹) →
    (∀ n, (Finset.univ.filter fun r => RevSeedReaction (Q n 2) r).card ≤ c) →
    (∀ q hq hq1 ε hε, let v := tot q hq hq1 ε hε
      (v.1 : ℝ) ≤ (S (rationalParameter q hq hq1)).toReal ∧
        (S (rationalParameter q hq hq1)).toReal ≤ (v.2 : ℝ) ∧ v.2 - v.1 < ε) ∧
    (∀ q hq hq1 ε hε a, rationalParameter q (le_of_lt hq) hq1 ≤ a →
      (infiniteSplitPi a {ω | ∃ w, recordCap (Lcap q hq hq1 (precisionIndex ε))
          (recordIndex q hq hq1 (Lcap q hq hq1 (precisionIndex ε)) ε hε) < w.length ∧
        InfiniteReversibleGenerated 2 (F ω) w}).toReal ≤ (S a).toReal + (ε : ℝ) / 2) ∧
    (∀ a r, (S a).toReal ≤ ((Fintype.card (J (sparseWitnessCap r))).choose r : ℝ) * (a : ℝ) ^ r) ∧
    (∀ d ε, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ lam hlam, lam < δ → (S (criticalOpenness lam hlam)).toReal < ε * lam ^ d) ∧
    (∀ n m K, 0 < n → 0 < m → ∀ p hp hp1 q hq hq1, 6 < nearFullPoolSize n m →
      q ≤ rationalPool p (nearFullPoolSize n m) → ∀ s hs hs1 ε hε,
      |(RAFEmergenceApprox.Generic.law (X := Molecule n) (fun _ : J n => rationalParameter p hp hp1)
          {ω | ∃ S, IsRevRAF (Q n 2) (fun x r => ω r x) S}).toReal - (S (rationalParameter s hs hs1)).toReal| ≤
        (rationalIntervalError
          (rationalEventProbability (J n) q (fun ω => splitSeedBool n (Lcap q hq hq1 m) fun r => ω (proj n r)) - 1 / m,
           ev (rationalPool p (Fintype.card (Molecule n))) K + (Fintype.card (Molecule (K + 2)) : ℚ) * c * p)
          (tot s hs hs1 ε hε) : ℝ)) ∧
    (∀ N k S x, x ∈ revClosure (Q N 2) S → 2 ^ (k + 1) < molLength x →
      ∃ T, ProductiveHistory (Q N 2) S k T ∧ T.card = k ∧ T ⊆ S) := by
  intro F ev tot hQ hbin hcoord_inj hprod hpref hcoord_eq hpull hS hbulk hgate
  have hmeasF : Measurable F := Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have hrc ell j : 2 ≤ recordCap ell j := by
    induction j with | zero => rfl | succ j ih => simp only [recordCap] at *; omega
  have hrest N L (ω : SplitField) :
      revClosure (Q N L) (Finset.univ.filter fun j => ω (coord N j)) =
        temporaryReactionClosure L (restrictedSplitReactions N (F ω)) := by
    rw [hpull]; congr 1; ext r
    simp only [restrictedSplitReactions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.of_eq (by simpa [F, literalSplitCoordinate] using congrArg ω (hcoord_eq N r).symm)
  have hesc_eq a K : (Measure.pi fun _ : J (2 * (K + 2)) => ambientCoordLaw a)
      {ω | ∃ x ∈ revClosure (Q _ 2) (Finset.univ.filter ω), K + 2 < (moleculeWord x).length} =
      (infiniteSplitPi a).map F (reversibleEscapeEvent 2 K) := by
    rw [infiniteSplitPi_pullback (coord _) (hcoord_inj _), Measure.map_apply hmeasF (measurableSet_reversibleEscapeEvent 2 K)]
    congr 1; ext ω; change (∃ x ∈ revClosure (Q _ 2) _, _) ↔ ∃ w, _ ∧ FiniteReversibleGenerated _ _ _ _
    rw [hrest]
    exact ⟨fun ⟨x, hx, hl⟩ => ⟨_, hl, x, hx, rfl⟩, fun ⟨_, hw, x, hx, he⟩ => ⟨x, hx, he ▸ hw⟩⟩
  have hcomp N (ω : J N → Prop) :
      computedClosure N 2 (Finset.univ.filter fun r => ω (proj N r)) =
        revClosure (Q N 2) (Finset.univ.filter ω) := by
    rw [hpull]; exact (closure_eq_fullClosure (binaryPolymerCRS N 2) _).symm
  have heval q hq hq1 K :
      (ev q K : ℝ) = ((Measure.pi fun _ : J (2 * (K + 2)) => ambientCoordLaw (rationalParameter q hq hq1))
          {ω | ∃ x ∈ revClosure (Q _ 2) (Finset.univ.filter ω), K + 2 < (moleculeWord x).length}).toReal := by
    rw [← rationalEventProbability_correct _ q hq hq1]; congr 2; ext ω
    simp only [Set.mem_ofPred_eq, splitEscapeBool, decide_eq_true_eq, hcomp, moleculeWord_length]
  have hsparse N (S' : Finset (J N)) (x : Molecule N) (hx : x ∈ revClosure (Q N 2) S') :
      molLength x ≤ 2 ^ (S'.card + 1) := by
    have hgen : ∀ (S' : Finset (J N)) (G : Finset (Molecule N)) (B : ℕ), (∀ y ∈ G, molLength y ≤ B) →
        ∀ k y, y ∈ revClosureAt { Q N 2 with food := G } S' k → molLength y ≤ B * 2 ^ S'.card := fun S' => by
      induction S' using Finset.strongInduction with
      | H S' ih =>
        intro G B hB k y hy
        by_cases hex : ∃ r ∈ S', RevEnabledLhs (Q N 2) G r ∨ RevEnabledRhs (Q N 2) G r
        · obtain ⟨r, hr, hen⟩ := hex
          let Q' : ReversibleCRS (Molecule N) (J N) := { Q N 2 with food := G ∪ (Q N 2).lhs r ∪ (Q N 2).rhs r }
          have hB' : ∀ z ∈ Q'.food, molLength z ≤ 2 * B := fun z hz => by
            have hlen := hbin N r
            have hbc : molLength (aL N r) ≤ B ∧ molLength (aR N r) ≤ B := by
              rcases hen with hen | hen
              · rw [RevEnabledLhs, hQ, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hen
                exact ⟨hB _ hen.1, hB _ hen.2⟩
              · rw [RevEnabledRhs, hQ, Finset.singleton_subset_iff] at hen; have := hB _ hen; omega
            simp only [Q', hQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with (hz | rfl | rfl) | rfl <;> [exact (hB z hz).trans (by omega); omega; omega; omega]
          have hsub j : revClosureAt { Q N 2 with food := G } S' j ⊆ revClosureAt Q' (S'.erase r) j := by
            induction j with
            | zero => exact Finset.subset_union_left.trans Finset.subset_union_left
            | succ j ihj =>
              intro z hz
              rcases Finset.mem_union.mp (revClosureStep_mono (Q := Q') Finset.Subset.rfl ihj hz) with hz | hz
              · exact Finset.mem_union_left _ hz
              · obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.mp hz
                by_cases hsr : s = r
                · subst hsr; exact revClosureAt_mono_stage Q' (S'.erase s) (Nat.zero_le _) (by
                    simp [RevEnabledLhs, RevEnabledRhs, apply_ite (z ∈ ·)] at hzs
                    rcases hzs with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Q', revClosureAt, h])
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨hsr, hs⟩, hzs⟩)
          have := ih (S'.erase r) (Finset.erase_ssubset hr) Q'.food (2 * B) hB' k y (hsub k hy)
          have hc : (S'.erase r).card + 1 = S'.card := by rw [Finset.card_erase_of_mem hr]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr⟩)
          rw [← hc, pow_succ]; linarith
        · have hconst j : ∀ y ∈ revClosureAt { Q N 2 with food := G } S' j, y ∈ G := by
            induction j with
            | zero => exact fun _ h => h
            | succ j ihj =>
              intro z hz; rcases Finset.mem_union.mp hz with hz | hz
              · exact ihj _ hz
              · obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
                simp [RevEnabledLhs, RevEnabledRhs, apply_ite (z ∈ ·)] at hzr
                exact (hex ⟨r, hr, hzr.imp (fun h => h.1.trans ihj) (fun h => h.1.trans ihj)⟩).elim
          exact (hB y (hconst k y hy)).trans (Nat.le_mul_of_pos_right B (by positivity))
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
    have := hgen S' (Q N 2).food 2 (fun y hy => (Finset.mem_filter.mp (by rw [hQ] at hy; exact hy : y ∈ binaryFood N 2)).2) k x hk
    rw [pow_succ']; exact this
  have hunif : ∀ q hq hq1 ε hε a, rationalParameter q (le_of_lt hq) hq1 ≤ a →
      (infiniteSplitPi a {ω | ∃ w, recordCap (Lcap q hq hq1 (precisionIndex ε))
          (recordIndex q hq hq1 (Lcap q hq hq1 (precisionIndex ε)) ε hε) < w.length ∧
        InfiniteReversibleGenerated 2 (F ω) w}).toReal ≤ (S a).toReal + (ε : ℝ) / 2 := by
    intro q hq hq1 ε hε a ha
    rw [hS a]
    let L := Lcap q hq hq1 (precisionIndex ε); let m := precisionIndex ε; let r := recordIndex q hq hq1 L ε hε
    have hm : 2 ≤ m := by unfold m precisionIndex; omega
    let μ0 := infiniteSplitPi a; let p : ENNReal := (toNNReal a : ENNReal); let PC := splitPrefixCoordinates
    let escMiss B v : Set SplitField :=
      {ω | (∃ w, B < w.length ∧ InfiniteReversibleGenerated 2 (F ω) w) ∧ ¬ FiniteReversibleGenerated B 2 (F ω) v}
    have hsurv : μ0 {ω | ∀ w ∈ actualBinaryWords L, InfiniteReversibleGenerated 2 (F ω) w} ≤
        μ0 {ω | ReversibleUnbounded 2 (F ω)} + (m : ENNReal)⁻¹ := by
      have htenEsc : Tendsto (fun K => μ0 (F ⁻¹' reversibleEscapeEvent 2 K)) atTop (𝓝 (μ0 {ω | ReversibleUnbounded 2 (F ω)})) := by
        rw [show {ω | ReversibleUnbounded 2 (F ω)} = ⋂ K, F ⁻¹' reversibleEscapeEvent 2 K by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
          exact ⟨fun h K => (reversibleEscapeEvent_iff 2 K (F ω)).mpr (h (K + 2)),
            fun h K => let ⟨w, hw, hg⟩ := (reversibleEscapeEvent_iff 2 K (F ω)).mp (h K); ⟨w, by omega, hg⟩⟩]
        exact tendsto_measure_iInter_atTop (fun K => ((measurableSet_reversibleEscapeEvent 2 K).preimage hmeasF).nullMeasurableSet)
          (fun K M hKM ω h => let ⟨w, hw, hg⟩ := (reversibleEscapeEvent_iff 2 M (F ω)).mp h
            (reversibleEscapeEvent_iff 2 K (F ω)).mpr ⟨w, by omega, hg⟩) ⟨0, measure_ne_top _ _⟩
      have htenSeed : Tendsto (fun N => μ0 {ω | ∀ w ∈ actualBinaryWords L, FiniteReversibleGenerated N 2 (F ω) w})
          atTop (𝓝 (μ0 {ω | ∀ w ∈ actualBinaryWords L, InfiniteReversibleGenerated 2 (F ω) w})) := by
        rw [show {ω | ∀ w ∈ actualBinaryWords L, InfiniteReversibleGenerated 2 (F ω) w} =
            ⋃ N, {ω | ∀ w ∈ actualBinaryWords L, FiniteReversibleGenerated N 2 (F ω) w} by
          ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨fun h => ?_, fun ⟨_, h⟩ w hw => finiteReversibleGenerated_to_infinite (h w hw)⟩
          have hcert {w} (hg : InfiniteReversibleGenerated 2 (F ω) w) : ∃ N, FiniteReversibleGenerated N 2 (F ω) w := by
            induction hg with
            | @food w hn hL => exact ⟨w.length, frg_food hn hL le_rfl⟩
            | @ligate u v _ _ ho ihu ihv =>
              obtain ⟨N, hN⟩ := ihu; obtain ⟨M, hM⟩ := ihv
              exact ⟨max (max N M) (u ++ v).length, frg_ligate (finiteReversibleGenerated_mono_cap (by omega) hN)
                (finiteReversibleGenerated_mono_cap (by omega) hM) ho (by omega)⟩
            | left hu hv _ ho ih => let ⟨N, hN⟩ := ih; exact ⟨N, (frg_cleave hu hv hN ho).1⟩
            | right hu hv _ ho ih => let ⟨N, hN⟩ := ih; exact ⟨N, (frg_cleave hu hv hN ho).2⟩
          choose f hf using fun w : actualBinaryWords L => hcert (h w.1 w.2)
          exact ⟨(actualBinaryWords L).attach.sup f, fun w hw => finiteReversibleGenerated_mono_cap
            (Finset.le_sup (f := f) (Finset.mem_attach _ ⟨w, hw⟩)) (hf ⟨w, hw⟩)⟩]
        exact tendsto_measure_iUnion_atTop fun _ _ hNM _ hf w hw => finiteReversibleGenerated_mono_cap hNM (hf w hw)
      refine ge_of_tendsto' (htenEsc.add_const _) fun K => le_of_tendsto htenSeed ?_
      filter_upwards [eventually_ge_atTop (m * Fintype.card (Molecule (K + 2)) + 1)] with N hlarge
      have hbulkN : μ0 {ω | m * (temporaryReactionClosure L (restrictedSplitReactions N (F ω))).card <
          (m - 1) * Fintype.card (Molecule N)} ≤ (m : ENNReal)⁻¹ := by
        have := hbulk q hq hq1 m (by omega) a ha N (by omega)
        rw [infiniteSplitPi_pullback (coord N) (hcoord_inj N)] at this
        simpa only [Set.mem_ofPred_eq, hrest] using this
      refine (seed_mass_split μ0 (fun M ω => temporaryReactionClosure M (restrictedSplitReactions N (F ω))) _ L m fun ω hs =>
        revClosure_seed_transfer (Q1 := binaryPolymerCRS N L) (Q2 := binaryPolymerCRS N 2) rfl rfl fun x hx =>
          let ⟨y, hy, he⟩ := hs _ ((mem_actualBinaryWords _ _).mpr ⟨moleculeWord_nonempty x, by rw [moleculeWord_length]; exact (Finset.mem_filter.mp hx).2⟩)
          moleculeWord_injective he ▸ hy).trans (add_le_add (measure_mono fun ω hω => by_contra fun h => ?_) hbulkN)
      have hc := (Finset.card_le_card (show temporaryReactionClosure 2 (restrictedSplitReactions N (F ω)) ⊆ binaryFood N (K + 2) from fun x hx =>
        mem_uf (Nat.le_of_not_gt fun hl => h ((reversibleEscapeEvent_iff 2 K (F ω)).mpr
          ⟨moleculeWord x, by simpa only [moleculeWord_length] using hl,
            finiteReversibleGenerated_to_infinite (N := N) ⟨x, hx, rfl⟩⟩)))).trans (binaryFood_card_le_cutoff N (K + 2))
      have hNcard : N ≤ Fintype.card (Molecule N) := by
        rw [card_molecules_exact]; have := Nat.lt_two_pow_self (n := N); rw [pow_succ]; omega
      have := Nat.le_mul_of_pos_left (Fintype.card (Molecule N)) (by omega : 0 < m - 1)
      change (m - 1) * _ ≤ m * _ at hω; nlinarith
    have hagree {M} {ω η : SplitField} (he : ∀ z ∈ PC M, ω z = η z) {N} (hN : N ≤ M) (u : List Bool) :
        FiniteReversibleGenerated N 2 (F ω) u ↔ FiniteReversibleGenerated N 2 (F η) u := by
      have heq : restrictedSplitReactions N (F ω) = restrictedSplitReactions N (F η) := by
        ext s; simp only [restrictedSplitReactions, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := (moleculeWord_cap (reactionProduct s)).trans hN
        exact Iff.of_eq (he _ (hpref M _ ((mem_splitPrefixCoordinates _ _).mpr
          ⟨h1, by have := reaction_length_add s; rw [moleculeWord_length, molLength_reactionProduct] at h1; omega⟩)))
      simp only [FiniteReversibleGenerated, heq]
    have hcontr v (hv0 : 0 < v.length) (hvL : v.length ≤ L) B (hB : 2 ≤ B) :
        μ0 (escMiss (2 * B + L) v) ≤ μ0 (escMiss B v) * (1 - p ^ (L + 1)) := by
      let Rec M (f : InfiniteSplitEnvironment) := ∃ w, w.length = M ∧ FiniteReversibleGenerated M 2 f w
      let Good (M : ℕ) (g : PC M → Prop) : Prop := ∃ ω, (fun z : PC M => ω z.1) = g ∧
        ¬ FiniteReversibleGenerated B 2 (F ω) v ∧ B < M ∧ Rec M (F ω) ∧ ∀ k, B < k → k < M → ¬ Rec k (F ω)
      let Idx := Finset.univ.filter fun i : Σ M : Fin (2 * B + 1), (PC M.1 → Prop) => Good i.1.1 i.2
      let D (i : Σ M : Fin (2 * B + 1), (PC M.1 → Prop)) : Set SplitField := {ω | (fun z : PC i.1.1 => ω z.1) = i.2}
      have hDprop {i ω} (hi : i ∈ Idx) (hω : ω ∈ D i) : ¬ FiniteReversibleGenerated B 2 (F ω) v ∧ B < i.1.1 ∧
          Rec i.1.1 (F ω) ∧ ∀ k, B < k → k < i.1.1 → ¬ Rec k (F ω) := by
        obtain ⟨ω0, h0, hnf, hB', ⟨w, hw, hgw⟩, hmin⟩ := (Finset.mem_filter.mp hi).2
        have he : ∀ z ∈ PC i.1.1, ω0 z = ω z := fun z hz => (congrFun h0 ⟨z, hz⟩).trans (congrFun hω ⟨z, hz⟩).symm
        exact ⟨fun h => hnf ((hagree he hB'.le v).mpr h), hB', ⟨w, hw, (hagree he le_rfl w).mp hgw⟩,
          fun k h1 h2 ⟨u, hu, hgu⟩ => hmin k h1 h2 ⟨u, hu, (hagree he h2.le u).mpr hgu⟩⟩
      have hmeas i (_ : i ∈ Idx) : MeasurableSet (D i) := by
        simpa [D] using ((measurable_of_finite fun η : PC i.1.1 → Prop => η = i.2).comp
            (Measurable.of_eval (f := fun (ω : SplitField) (z : PC i.1.1) => ω z.1) fun z => measurable_pi_apply z.1))
          (MeasurableSet.singleton True)
      have hdis : (Idx : Set _).PairwiseDisjoint D := fun i hi j hj hij => Set.disjoint_left.mpr fun _ h1 h2 => by
        by_cases hM : i.1 = j.1
        · rcases i with ⟨M, _⟩; rcases j with ⟨N, _⟩; dsimp at hM; subst N
          exact hij (congrArg (Sigma.mk M) (h1.symm.trans h2))
        · have hne : i.1.1 ≠ j.1.1 := fun h => hM (Fin.ext h)
          exact (lt_or_gt_of_ne hne).elim (fun h => (hDprop hj h2).2.2.2 i.1.1 (hDprop hi h1).2.1 h (hDprop hi h1).2.2.1)
            (fun h => (hDprop hi h1).2.2.2 j.1.1 (hDprop hj h2).2.1 h (hDprop hj h2).2.2.1)
      have hpiece i (hi : i ∈ Idx) : μ0 (escMiss (2 * B + L) v ∩ D i) ≤ μ0 (D i) * (1 - p ^ (L + 1)) := by
        obtain ⟨ω, hω, _, hBM, ⟨w, hw, hg0⟩, _⟩ := (Finset.mem_filter.mp hi).2
        have hMB : i.1.1 ≤ 2 * B := Nat.le_of_lt_succ i.1.2
        let T : Finset (List Bool × ℕ) := insert (idx (w ++ v, w.length))
          ((Finset.univ : Finset (Fin v.length)).image fun j => idx (w ++ v.take (j.1 + 1), w.length + j.1))
        have hdisT : Disjoint (PC i.1.1) T := Finset.disjoint_left.mpr fun z hz ht => by
          have hl := ((mem_splitPrefixCoordinates i.1.1 z).mp hz).1
          rcases Finset.mem_insert.mp ht with rfl | ht <;> [skip; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht] <;>
            (rw [hprod] at hl; simp at hl; omega)
        have hs : escMiss (2 * B + L) v ∩ D i ⊆ D i ∩ {η | ¬ ∀ z : T, η z.1} := fun η hη =>
          ⟨hη.2, fun hopen => hη.1.2 (finiteReversibleGenerated_mono_cap (show w.length + v.length ≤ 2 * B + L by omega) (by
            have hgw : FiniteReversibleGenerated (w.length + v.length) 2 (F η) w :=
              finiteReversibleGenerated_mono_cap (by omega) <| hw ▸ (hagree
                (fun z hz => (congrFun hω ⟨z, hz⟩).trans (congrFun hη.2 ⟨z, hz⟩).symm) le_rfl w).mp hg0
            have happ k (hk : k ≤ v.length) : FiniteReversibleGenerated (w.length + v.length) 2 (F η) (w ++ v.take k) := by
              induction k with
              | zero => simpa using hgw
              | succ k ih =>
                have htk : v.take (k + 1) = v.take k ++ [v[k]] := List.take_add_one ▸ by simp [List.getElem?_eq_getElem (by omega : k < v.length)]
                rw [htk, ← List.append_assoc]
                refine frg_ligate (ih (by omega)) (frg_food (by simp) (by simp) (by simp; omega)) ?_ (by simp)
                simpa only [F, List.append_assoc, ← htk, show (w ++ v.take k).length = w.length + k by simp; omega] using
                  hopen ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)⟩
            exact (frg_cleave (List.ne_nil_of_length_pos (by omega)) (List.ne_nil_of_length_pos hv0)
              (by simpa [List.take_of_length_le] using happ v.length le_rfl)
              (hopen ⟨_, Finset.mem_insert_self _ _⟩)).2))⟩
        have hpf : μ0 (D i ∩ {η | ¬ ∀ z : T, η z.1}) = μ0 (D i) * (1 - p ^ T.card) := by
          have hp := (((iIndepFun_infinitePi (P := fun _ => ambientCoordLaw a) fun _ => measurable_id).indepFun_finset
            (PC i.1.1) T hdisT fun z => measurable_pi_apply z).comp
            (measurable_of_finite (· = i.2)) (measurable_of_finite fun (η : T → Prop) => ¬ ∀ z, η z)).measure_inter_preimage_eq_mul
            {True} {True} (MeasurableSet.singleton True) (MeasurableSet.singleton True)
          have hfail : μ0 {η | ¬ ∀ z : T, η z.1} = 1 - p ^ T.card := by
            rw [show {η : SplitField | ¬ ∀ z : T, η z.1} = {η | (fun z : T => η z.1) ∈ {v : T → Prop | ¬ ∀ z, v z}} from rfl,
              ← infiniteSplitPi_pullback Subtype.val Subtype.val_injective]
            change (Measure.pi fun _ : T => ambientCoordLaw a) ({v | ∀ z, v z}ᶜ) = _
            rw [measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
              show {v : T → Prop | ∀ z, v z} = ((Finset.univ : Finset T) : Set T).pi fun _ => {True} by ext; simp, Measure.pi_pi_finset]
            simp [ambientCoordLaw, p]
          simp only [Function.comp_def, id_eq, Set.preimage, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hp
          exact hp.trans (by rw [← hfail]; rfl)
        refine (measure_mono hs).trans (hpf.le.trans ?_)
        have hcardT : T.card ≤ L + 1 := (Finset.card_insert_le _ _).trans <|
          Nat.add_le_add_right (Finset.card_image_le.trans (by simpa using hvL)) 1
        exact mul_le_mul_right (tsub_le_tsub_left (pow_le_pow_of_le_one (zero_le : 0 ≤ p)
          (by dsimp [p]; exact_mod_cast a.2.2) hcardT) 1) _
      have hcover : escMiss (2 * B + L) v ⊆ ⋃ i ∈ Idx, escMiss (2 * B + L) v ∩ D i := fun ω hω => by
        obtain ⟨w, _, hg⟩ := hω.1
        obtain ⟨u, hu, hu2, hug⟩ := escape_has_bounded_record hB ⟨w, by omega, hg⟩
        have hex : ∃ M, B < M ∧ Rec M (F ω) := ⟨u.length, hu, u, rfl, hug⟩
        have hlt : Nat.find hex < 2 * B + 1 := Nat.lt_succ_of_le ((Nat.find_min' hex ⟨hu, u, rfl, hug⟩).trans hu2)
        exact Set.mem_iUnion₂.mpr ⟨⟨⟨Nat.find hex, hlt⟩, fun z => ω z.1⟩,
          mem_uf ⟨ω, rfl, fun hg => hω.2 (finiteReversibleGenerated_mono_cap (by omega) hg),
            (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ hBk hk hr => Nat.find_min hex hk ⟨hBk, hr⟩⟩, hω, rfl⟩
      have hsub : (⋃ i ∈ Idx, D i) ⊆ escMiss B v := fun ω hω => by
        obtain ⟨i, hi, hD⟩ := Set.mem_iUnion₂.mp hω; obtain ⟨h1, hB', ⟨w, hw, hg⟩, _⟩ := hDprop hi hD
        exact ⟨⟨w, by omega, finiteReversibleGenerated_to_infinite hg⟩, h1⟩
      exact ((measure_mono hcover).trans (measure_biUnion_finset_le _ _)).trans <|
        (Finset.sum_le_sum hpiece).trans <| by
          rw [← Finset.sum_mul, ← measure_biUnion_finset hdis hmeas]
          exact mul_le_mul_left (measure_mono hsub) _
    have hrep v (hv0 : 0 < v.length) (hvL : v.length ≤ L) j :
        μ0 (escMiss (recordCap L j) v) ≤ (1 - p ^ (L + 1)) ^ j := by
      induction j with
      | zero => simpa using (prob_le_one : μ0 (escMiss _ v) ≤ 1)
      | succ j ih => exact (hcontr v hv0 hvL _ (hrc _ _)).trans (by rw [pow_succ]; exact mul_le_mul' ih le_rfl)
    let Ev : Set SplitField := {ω | ∃ w, recordCap L r < w.length ∧ InfiniteReversibleGenerated 2 (F ω) w}
    let H : Set SplitField := {ω | ∀ v ∈ actualBinaryWords L, FiniteReversibleGenerated (recordCap L r) 2 (F ω) v}
    have hbad : μ0 (Ev ∩ Hᶜ) ≤ ((actualBinaryWords L).card : ENNReal) * (1 - p ^ (L + 1)) ^ r :=
      calc _ ≤ μ0 (⋃ v ∈ actualBinaryWords L, escMiss (recordCap L r) v) := measure_mono fun ω hω => by
            have h2 : ¬ ∀ v ∈ actualBinaryWords L, FiniteReversibleGenerated (recordCap L r) 2 (F ω) v := hω.2
            push Not at h2; obtain ⟨v, hv, hm⟩ := h2; exact Set.mem_iUnion₂.mpr ⟨v, hv, hω.1, hm⟩
        _ ≤ ∑ v ∈ actualBinaryWords L, μ0 (escMiss (recordCap L r) v) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _v ∈ actualBinaryWords L, (1 - p ^ (L + 1)) ^ r := Finset.sum_le_sum fun v hv =>
            let h := (mem_actualBinaryWords v L).mp hv; hrep v (List.length_pos_iff.mpr h.1) h.2 r
        _ = _ := by simp
    have htrunc : μ0 Ev ≤ μ0 {ω | ReversibleUnbounded 2 (F ω)} + (m : ENNReal)⁻¹ + ((actualBinaryWords L).card : ENNReal) * (1 - p ^ (L + 1)) ^ r :=
      ((measure_mono (show Ev ⊆ (Ev ∩ Hᶜ) ∪ H from fun ω hω => if hh : ω ∈ H then Or.inr hh else Or.inl ⟨hω, hh⟩)).trans
        (measure_union_le _ _)).trans (by
          simpa only [add_comm] using add_le_add hbad
            ((measure_mono (show H ⊆ _ from fun ω hω v hv => finiteReversibleGenerated_to_infinite (hω v hv))).trans hsurv))
    have hp1 : p ^ (L + 1) ≤ 1 := pow_le_one₀ (by positivity) (by dsimp [p]; exact_mod_cast a.2.2)
    have hr := ENNReal.toReal_mono (by finiteness) htrunc
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (measure_ne_top _ _) (by simp [show m ≠ 0 by omega]),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hp1 (by simp), ENNReal.toReal_pow, ENNReal.toReal_inv] at hr
    simp only [p, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.coe_toReal, coe_toNNReal, ← one_div] at hr
    have hp : 1 / (m : ℝ) ≤ (ε : ℝ) / 4 := by
      have : (4 : ℝ) / ε ≤ m := by exact_mod_cast (Nat.le_ceil _).trans (by simp [m, precisionIndex])
      rw [div_le_iff₀ (by positivity)] at this ⊢; nlinarith
    have hrec : ((actualBinaryWords L).card : ℝ) * (1 - (a : ℝ) ^ (L + 1)) ^ r ≤ (ε : ℝ) / 4 := by
      have hspecR := (Rat.cast_le (K := ℝ)).mpr (Nat.find_spec (geometricTest_exists (1 - q ^ (L + 1)) (2 ^ (L + 1)) (ε / 4)
        (repair_ratio q hq hq1 L).1 (repair_ratio q hq hq1 L).2 (by positivity))).2
      push_cast at hspecR
      have hc : ((actualBinaryWords L).card : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
        exact_mod_cast (actualBinaryWords_card L ▸ Nat.sub_le _ _ : (actualBinaryWords L).card ≤ 2 ^ (L + 1))
      have hqa : (q : ℝ) ≤ a := ha; have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
      have h0 : (0 : ℝ) ≤ 1 - (a : ℝ) ^ (L + 1) := sub_nonneg.mpr (pow_le_one₀ a.2.1 a.2.2)
      exact (by gcongr : _ ≤ (2 : ℝ) ^ (L + 1) * (1 - (q : ℝ) ^ (L + 1)) ^ r).trans hspecR
    linarith
  have hpow a r : (S a).toReal ≤ ((Fintype.card (J (sparseWitnessCap r))).choose r : ℝ) * (a : ℝ) ^ r := by
    let P := (Finset.univ : Finset (J (sparseWitnessCap r))).powersetCard r
    have hle : S a ≤ (Measure.pi fun _ : J (2 * (2 ^ (r + 1) + 2)) => ambientCoordLaw a)
        {ω | ∃ x ∈ revClosure (Q _ 2) (Finset.univ.filter ω), 2 ^ (r + 1) + 2 < (moleculeWord x).length} := by
      rw [hS a, hesc_eq a (2 ^ (r + 1)), Measure.map_apply hmeasF (measurableSet_reversibleEscapeEvent 2 _)]
      exact measure_mono fun ω h => (reversibleEscapeEvent_iff 2 _ (F ω)).mpr (h _)
    have hsub : {ω : J (sparseWitnessCap r) → Prop |
        ∃ x ∈ revClosure (Q _ 2) (Finset.univ.filter fun j => ω j), 2 ^ (r + 1) + 2 < (moleculeWord x).length} ⊆
        ⋃ T ∈ P, {ω | ∀ j ∈ T, ω j} := fun ω ⟨x, hx, hl⟩ => by
      have hcard : r ≤ (Finset.univ.filter fun j => ω j).card := by_contra fun hn =>
        absurd ((hsparse _ _ x hx).trans (Nat.pow_le_pow_right (by omega) (by omega : _ + 1 ≤ r + 1)))
          (by rw [← moleculeWord_length]; omega)
      obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hcard
      exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, fun j hj => (Finset.mem_filter.mp (hT hj)).2⟩
    simpa using ENNReal.toReal_mono (by finiteness) <|
      calc S a ≤ (Measure.pi fun _ => ambientCoordLaw a) (⋃ T ∈ P, {ω | ∀ j ∈ T, ω j}) := hle.trans (measure_mono hsub)
        _ ≤ ∑ T ∈ P, (Measure.pi fun _ => ambientCoordLaw a) {ω | ∀ j ∈ T, ω j} := measure_biUnion_finset_le _ _
        _ = ∑ _T ∈ P, (toNNReal a : ENNReal) ^ r := Finset.sum_congr rfl fun T hT => by
            rw [show {ω : J _ → Prop | ∀ j ∈ T, ω j} = (T : Set _).pi fun _ => {True} by ext; simp, Measure.pi_pi_finset]
            simp [ambientCoordLaw, (Finset.mem_powersetCard.mp hT).2]
        _ = ((Fintype.card (J (sparseWitnessCap r))).choose r : ENNReal) * (toNNReal a : ENNReal) ^ r := by simp [P]
  have henc q hq hq1 ε hε :
      let v := tot q hq hq1 ε hε
      (v.1 : ℝ) ≤ (S (rationalParameter q hq hq1)).toReal ∧
        (S (rationalParameter q hq hq1)).toReal ≤ (v.2 : ℝ) ∧ v.2 - v.1 < ε := by
    by_cases h : q = 0
    · subst q
      have hz : (S 0).toReal ≤ 0 := by simpa only [Set.Icc.coe_zero, pow_one, mul_zero] using hpow 0 1
      simp [tot, show rationalParameter 0 hq hq1 = 0 from Subtype.ext (by simp [rationalParameter]),
        le_antisymm hz ENNReal.toReal_nonneg, hε]
    · simp only [tot, dite_eq_right h]
      have hq' := lt_of_le_of_ne hq (Ne.symm h); set L := Lcap q hq' hq1 (precisionIndex ε)
      set K := recordCap L (recordIndex q hq' hq1 L ε hε); have hK := hrc L (recordIndex q hq' hq1 L ε hε)
      have he : (ev q (K - 2) : ℝ) = (infiniteSplitPi (rationalParameter q hq hq1)
            {ω | ∃ w, K < w.length ∧ InfiniteReversibleGenerated 2 (F ω) w}).toReal := by
        rw [heval q hq hq1 (K - 2), hesc_eq, Measure.map_apply hmeasF (measurableSet_reversibleEscapeEvent 2 (K - 2))]
        congr 2; ext ω; change _ ↔ (∃ w : List Bool, K < w.length ∧ _)
        rw [Set.mem_preimage, reversibleEscapeEvent_iff, show K - 2 + 2 = K by omega]
      have hu := hunif q hq' hq1 ε hε _ le_rfl
      have hl := ENNReal.toReal_mono (measure_ne_top _ _) (show S (rationalParameter q hq hq1) ≤
        infiniteSplitPi (rationalParameter q hq hq1) {ω | ∃ w, K < w.length ∧ InfiniteReversibleGenerated 2 (F ω) w} by
          rw [hS]; exact measure_mono fun _ h' => h' K)
      exact ⟨by push_cast; linarith, by linarith, by linarith⟩
  refine ⟨henc, hunif, hpow, fun d ε hε => ?_, fun n m K hn hm p hp hp1 q hq hq1 hk hpool s hs hs1 ε hε => ?_,
    fun N k S' x hx hlen => ?_⟩
  · let cc : ℝ := (Fintype.card (J (sparseWitnessCap (d + 1)))).choose (d + 1)
    refine ⟨ε / (cc + 1), by positivity, fun lam hlam hlamδ => ?_⟩
    set x : ℝ := (criticalOpenness lam hlam : ℝ)
    have hx0 : 0 < x := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam))
    have hx1 : x ≤ lam := by change 1 - Real.exp (-lam) ≤ lam; linarith [Real.add_one_le_exp (-lam)]
    have hca : cc * x < ε := by
      have := (lt_div_iff₀ (show 0 < cc + 1 by positivity)).mp (hx1.trans_lt hlamδ); nlinarith [show (0 : ℝ) ≤ cc by positivity]
    have hb := hpow (criticalOpenness lam hlam) (d + 1); rw [pow_succ] at hb
    have hp := mul_lt_mul_of_pos_right hca (pow_pos hx0 d)
    exact (by dsimp [cc] at hp; nlinarith : (S _).toReal < ε * x ^ d).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 d) hε.le)
  · let a := rationalParameter p hp hp1; let L := Lcap q hq hq1 m; let Qn := Q n 2; let X := Molecule n; let R := J n
    let cat (ω : R → X → Prop) (C : Finset X) : Finset R := Finset.univ.filter fun r => ∃ x ∈ C, ω r x
    let μ := law (X := X) (fun _ : R => a)
    have hpool_stat (C : Finset X) (stat : Finset R → Prop) :
        μ {ω | stat (cat ω C)} = (Measure.pi fun _ : R => ambientCoordLaw (fixedPoolParameter a C.card)) {q | stat (Finset.univ.filter q)} := by
      have hmap : μ.map (fun ω r => ∃ x ∈ C, ω r x) = Measure.pi fun _ : R => ambientCoordLaw (fixedPoolParameter a C.card) := by
        rw [show μ = Measure.pi fun _ : R => colLaw X a from rfl,
          Measure.pi_map_pi (f := fun (_ : R) (v : X → Prop) => ∃ x ∈ C, v x) fun _ => (measurable_of_finite _).aemeasurable]
        simp_rw [colLaw_pool_map]
      rw [← hmap, map_apply_fin]; congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, cat]; convert Iff.rfl
    have hpb (k : ℕ) : 0 ≤ rationalPool p k ∧ rationalPool p k ≤ 1 :=
      ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)),
        by unfold rationalPool; linarith [pow_nonneg (sub_nonneg.mpr hp1) k]⟩
    have hpe (k : ℕ) : rationalParameter (rationalPool p k) (hpb k).1 (hpb k).2 = fixedPoolParameter a k :=
      Subtype.ext (by simp [rationalParameter, rationalPool, fixedPoolParameter, a])
    have hqpool : rationalParameter q hq.le hq1 ≤ fixedPoolParameter a (nearFullPoolSize n m) := by
      rw [← hpe]; exact (Rat.cast_le (K := ℝ)).mpr hpool
    have hpeel : (Measure.pi fun _ : R => ambientCoordLaw (rationalParameter q hq.le hq1))
        {ω | (m - 1) * Fintype.card X ≤ m * (revClosure Qn (Finset.univ.filter ω)).card} ≤
        μ {ω | ∃ S, IsRevRAF Qn (fun x r => ω r x) S} := by
      let cl := revClosure Qn; have hcl := revClosure_mono Qn
      let peel (r : Finset X → Finset R) : ℕ → Finset R := Nat.rec (r Finset.univ) fun _ A => r (cl A)
      let k := nearFullPoolSize n m; let T := Fintype.card R
      have hcat_mono (ω : R → X → Prop) : Monotone (cat ω) := fun _ _ h _ hr =>
        let ⟨x, hx, hω⟩ := (Finset.mem_filter.mp hr).2; mem_uf ⟨x, h hx, hω⟩
      let e0 := Fintype.equivFin X
      let seg (j : ℕ) : Finset X := (Finset.univ.filter fun i : Fin (Fintype.card X) => i.1 < j).map e0.symm.toEmbedding
      have hseg_mono : Monotone seg := fun _ _ hab => Finset.map_subset_map.mpr fun _ hi => mem_uf ((Finset.mem_filter.mp hi).2.trans_le hab)
      have hseg_card : (seg k).card = k := by
        rw [Finset.card_map, Fin.card_filter_val_lt]
        exact min_eq_right ((Nat.mul_le_mul_right _ (Nat.sub_le m 1)).trans (Nat.mul_div_le _ _))
      have hanti_at (resp : Finset X → Finset R) (hr : Monotone resp) : Antitone (peel resp) :=
        antitone_nat_of_succ_le fun t => by
          induction t with | zero => exact hr (Finset.subset_univ _) | succ _ ih => exact hr (hcl ih)
      have hmass : (Measure.pi fun _ : R => ambientCoordLaw (rationalParameter q hq.le hq1))
          {ω | (m - 1) * Fintype.card X ≤ m * (cl (Finset.univ.filter ω)).card} ≤
          (Measure.pi fun _ : R => ambientCoordLaw (rationalParameter q hq.le hq1)) {ω | k ≤ (cl (Finset.univ.filter ω)).card} :=
        measure_mono fun ω hω => by
          have := Nat.mul_le_mul_left (m - 1) (Nat.div_mul_le_self (Fintype.card X) m)
          change (m - 1) * _ ≤ m * _ at hω; dsimp [k, nearFullPoolSize]; nlinarith
      have hmono := product_increasing_mono (fun _ : R => rationalParameter q hq.le hq1) (fun _ => fixedPoolParameter a k) (fun _ => hqpool)
        (fun ω => k ≤ (cl (Finset.univ.filter ω)).card) fun _ _ hxy hx =>
          hx.trans (Finset.card_le_card (hcl fun _ hr => mem_uf (hxy _ (Finset.mem_filter.mp hr).2)))
      have hbar : (Measure.pi fun _ : R => ambientCoordLaw (fixedPoolParameter a k))
          {q | k ≤ (cl (Finset.univ.filter q)).card} ≤ μ {ω | k ≤ (cl (peel (cat ω) T)).card} := by
        rw [show fixedPoolParameter a k = fixedPoolParameter a (seg k).card by rw [hseg_card],
          ← hpool_stat (seg k) (fun A => k ≤ (cl A).card)]
        have hstat : μ {ω | k ≤ (cl (peel (cat ω) T)).card} =
            μ {ω | k ≤ (cl (peel (fun C => cat ω (seg C.card)) T)).card} := by
          let S : Finset (Fin (T + 1) → Finset R) := Finset.univ.filter fun H => Antitone H ∧ k ≤ (cl (H (Fin.last T))).card
          have hsplit (resp : (R → X → Prop) → Finset X → Finset R) (hrm : ∀ ω, Monotone (resp ω)) :
              μ {ω | k ≤ (cl (peel (resp ω) T)).card} = ∑ H ∈ S, μ {ω | ∀ t : Fin (T + 1), peel (resp ω) t = H t} := by
            rw [← measure_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
              hne (funext fun t => (h1 t).symm.trans (h2 t))) fun _ _ => (Set.toFinite _).measurableSet]
            congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨fun t => peel (resp ω) t, ⟨fun _ _ hab => hanti_at _ (hrm ω) hab, h⟩, fun _ => rfl⟩,
              fun ⟨H, hH, he⟩ => by have := he (Fin.last T); rw [Fin.val_last] at this; exact this ▸ hH.2⟩
          rw [hsplit cat hcat_mono, hsplit (fun ω C => cat ω (seg C.card)) fun ω _ _ h => hcat_mono ω (hseg_mono (Finset.card_le_card h))]
          refine Finset.sum_congr rfl fun H hH => ?_
          have hanti : Antitone H := (Finset.mem_filter.mp hH).2.1
          let P : Fin (T + 1) → Finset X := fun | ⟨0, _⟩ => Finset.univ | ⟨j + 1, _⟩ => cl (H ⟨j, by omega⟩)
          have hP : Antitone P := fun ⟨u, _⟩ ⟨v, _⟩ hab => by
            cases u with | zero => exact Finset.subset_univ _ | succ u =>
            cases v with | zero => simp at hab | succ v => exact hcl (hanti (show (⟨u, _⟩ : Fin (T + 1)) ≤ ⟨v, _⟩ from Nat.le_of_succ_le_succ hab))
          have hdown {s} (A : Finset (Fin s)) (hd : ∀ {j l}, j ≤ l → l ∈ A → j ∈ A) (i : Fin s) :
              i ∈ A ↔ i.1 < A.card := ⟨fun hi => by
                have := Finset.card_le_card (s := Finset.univ.filter (·.1 < i.1 + 1)) fun _ hj =>
                  hd (Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2) hi
                rwa [Fin.card_filter_val_lt, min_eq_right i.2] at this,
              fun hlt => by_contra fun hn => by
                have := Finset.card_le_card (t := Finset.univ.filter (·.1 < i.1)) fun _ hj =>
                  mem_uf (lt_of_not_ge fun h => hn (hd h hj))
                rw [Fin.card_filter_val_lt, min_eq_right i.2.le] at this; omega⟩
          let f (x : X) : ℕ := (Finset.univ.filter fun t => x ∈ P t).card
          have hf t x : x ∈ P t ↔ t.1 < f x := by
            simpa using hdown (Finset.univ.filter fun s => x ∈ P s)
              (fun hjk hl => mem_uf (hP hjk (Finset.mem_filter.mp hl).2)) t
          let π := Tuple.sort fun i => OrderDual.toDual (f (e0.symm i))
          let e := e0.trans (π.trans e0.symm)
          have he t x : e x ∈ P t ↔ x ∈ seg (P t).card := by
            let A := Finset.univ.filter fun j => e0.symm (π j) ∈ P t
            have hcard : A.card = (P t).card := by
              rw [show A = (P t).map (e0.trans π.symm).toEmbedding by ext; simp [A, ← Equiv.eq_symm_apply], Finset.card_map]
            simpa [A, e, seg, hcard] using hdown A (fun hjk hl => mem_uf ((hf t _).2
              (((hf t _).1 (Finset.mem_filter.mp hl).2).trans_le
                (OrderDual.toDual_le_toDual.1 (Tuple.monotone_sort (fun i => OrderDual.toDual (f (e0.symm i))) hjk))))) (e0 x)
          let φ (ω : R → X → Prop) : R → X → Prop := fun r x => ω r (e x)
          have hmap : μ.map φ = μ := by
            rw [show μ = Measure.pi fun _ : R => colLaw X a from rfl,
              Measure.pi_map_pi (f := fun _ (v : X → Prop) x => v (e x)) fun _ => (measurable_of_finite _).aemeasurable]
            congr 1; funext _
            rw [show (fun (v : X → Prop) x => v (e x)) = Equiv.piCongrLeft (fun _ : X => Prop) e.symm by ext; simp [Equiv.piCongrLeft]]
            exact (measurePreserving_piCongrLeft (fun _ : X => ambientCoordLaw a) e.symm).map_eq
          conv_rhs => rw [← hmap, map_apply_fin]
          congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          have hstep t : cat ω (P t) = cat (φ ω) (seg (P t).card) := by
            ext r; simp only [cat, Finset.mem_filter, Finset.mem_univ, true_and, φ]
            exact ⟨fun ⟨x, hx, hω⟩ => ⟨e.symm x, (he t _).1 (by simpa using hx), by simpa using hω⟩,
              fun ⟨x, hx, hω⟩ => ⟨e x, (he t _).2 hx, hω⟩⟩
          have hiff (r1 r2 : Finset X → Finset R) (hr : ∀ t, r1 (P t) = r2 (P t))
              (h : ∀ t : Fin (T + 1), peel r1 t = H t) : ∀ t : Fin (T + 1), peel r2 t = H t := fun ⟨t, ht⟩ => by
            induction t with
            | zero => exact (hr ⟨0, ht⟩).symm.trans (h ⟨0, ht⟩)
            | succ j ih =>
              change r2 (cl (peel r2 j)) = _; rw [ih (by omega), ← hr ⟨j + 1, ht⟩]
              simpa only [P, ← h ⟨j, by omega⟩] using h ⟨j + 1, ht⟩
          exact ⟨hiff _ (fun C => cat (φ ω) (seg C.card)) hstep, hiff (fun C => cat (φ ω) (seg C.card)) _ fun t => (hstep t).symm⟩
        rw [hstat]; refine measure_mono fun ω hω => ?_
        have hmc : Monotone fun j => cat ω (seg j) := (hcat_mono ω).comp hseg_mono
        have hsub t : cat ω (seg k) ⊆ peel (fun C => cat ω (seg C.card)) t := by
          induction t with
          | zero => exact hmc (hω.trans (Finset.card_le_univ _))
          | succ _ ih => exact hmc (hω.trans (Finset.card_le_card (hcl ih)))
        exact hω.trans (Finset.card_le_card (hcl (hsub T)))
      refine hmass.trans (hmono.trans (hbar.trans (measure_mono fun ω hω => ?_)))
      let aa := peel (cat ω); set A := aa T
      have hstab : cat ω (cl A) = A := by
        have hanti := hanti_at _ (hcat_mono ω)
        have hlt {t} (h : aa (t + 1) ≠ aa t) : (aa (t + 1)).card < (aa t).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hanti (Nat.le_succ t), h⟩)
        have hstep t : (aa t).card + t ≤ T ∨ aa (t + 1) = aa t := by
          induction t with
          | zero => exact Or.inl (by simpa using Finset.card_le_univ _)
          | succ t ih =>
            exact (Classical.em _).elim (fun he => Or.inr (congrArg (fun S => cat ω (cl S)) he))
              fun he => Or.inl (by have := hlt he; have := ih.resolve_right he; omega)
        exact (hstep T).elim (fun h => by_contra fun hn => by have := hlt hn; omega) id
      let U := A.filter fun r => Qn.lhs r ⊆ cl A ∧ Qn.rhs r ⊆ cl A
      have hrev j : revClosureAt Qn A j ⊆ revClosureAt Qn U j := by
        induction j with
        | zero => exact Finset.Subset.rfl
        | succ j ih =>
          intro y hy; simp [revClosureAt, revClosureStep, RevEnabledLhs, RevEnabledRhs, apply_ite (y ∈ ·)] at hy ⊢
          rcases hy with hy | ⟨r, hr, h⟩
          · exact Or.inl (ih hy)
          · refine Or.inr ⟨r, Finset.mem_filter.mpr ⟨hr, ?_, ?_⟩,
              h.imp (fun h => ⟨h.1.trans ih, h.2⟩) (fun h => ⟨h.1.trans ih, h.2⟩)⟩ <;>
            · intro z hz; refine mem_uf ⟨j + 1, ?_⟩
              simp [revClosureAt, revClosureStep, RevEnabledLhs, RevEnabledRhs, apply_ite (z ∈ ·)]
              rcases h with ⟨hl, _⟩ | ⟨hr', _⟩
              · first | exact Or.inl (hl hz) | exact Or.inr ⟨r, hr, Or.inl ⟨hl, hz⟩⟩
              · first | exact Or.inr ⟨r, hr, Or.inr ⟨hr', hz⟩⟩ | exact Or.inl (hr' hz)
      have hUA : cl A = cl U := Finset.Subset.antisymm
        (fun _ hx => let ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2; mem_uf ⟨j, hrev j hj⟩) (hcl (Finset.filter_subset _ _))
      refine ⟨U, ?_, fun r hr => ?_, fun r hr => ?_⟩
      · by_contra he
        have hf j : revClosureAt Qn U j = binaryFood n 2 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp he]
          induction j with | zero => dsimp [revClosureAt, Qn]; rw [hQ] | succ _ ih => simp [revClosureAt, revClosureStep, ih]
        have hs : cl A ⊆ binaryFood n 2 := fun x hx => let ⟨j, hj⟩ := (Finset.mem_filter.mp (hUA ▸ hx)).2; hf j ▸ hj
        have := (Finset.card_le_card hs).trans ((binaryFood_card_le_cutoff n 2).trans_eq (by decide : Fintype.card (Molecule 2) = 6))
        change k ≤ (cl A).card at hω; omega
      · have hsub : Qn.lhs r ∪ Qn.rhs r ⊆ cl U := hUA ▸ Finset.union_subset (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
        choose f hf using fun y : ↥(Qn.lhs r ∪ Qn.rhs r) => (Finset.mem_filter.mp (hsub y.2)).2
        exact ⟨(Qn.lhs r ∪ Qn.rhs r).attach.sup f, fun y hy =>
          revClosureAt_mono_stage Qn U (Finset.le_sup (f := f) (Finset.mem_attach _ ⟨y, hy⟩)) (hf ⟨y, hy⟩)⟩
      · obtain ⟨x, hx, hωx⟩ := (Finset.mem_filter.mp (hstab.symm ▸ (Finset.mem_filter.mp hr).1)).2
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (hUA ▸ hx)).2; exact ⟨x, j, hj, hωx⟩
    have hlow := (seed_mass_split (Measure.pi fun _ : R => ambientCoordLaw (rationalParameter q hq.le hq1))
        (fun M ω => revClosure (Q n M) (Finset.univ.filter ω)) _ L m fun ω h =>
          revClosure_seed_transfer (by rw [hQ, hQ]) (by rw [hQ, hQ]) (by rw [hQ]; exact h)).trans
      (add_le_add hpeel (hbulk q hq hq1 m hm _ le_rfl n hn))
    have hcap : (Measure.pi fun _ : R => ambientCoordLaw (fixedPoolParameter a (Fintype.card X)))
        {ω | ∃ x ∈ revClosure Qn (Finset.univ.filter ω), K + 2 < molLength x} ≤
        (Measure.pi fun _ : J (2 * (K + 2)) => ambientCoordLaw (fixedPoolParameter a (Fintype.card X)))
          {ω | ∃ x ∈ revClosure (Q _ 2) (Finset.univ.filter ω), K + 2 < (moleculeWord x).length} := by
      rw [hesc_eq, infiniteSplitPi_pullback (coord n) (hcoord_inj n),
        Measure.map_apply hmeasF (measurableSet_reversibleEscapeEvent 2 K)]
      refine measure_mono fun ω h => ?_
      change ∃ x ∈ revClosure Qn _, _ at h; rw [hrest] at h; obtain ⟨x, hx, hl⟩ := h
      exact (reversibleEscapeEvent_iff 2 K (F ω)).mpr
        ⟨_, by simpa [moleculeWord_length] using hl, finiteReversibleGenerated_to_infinite (N := n) ⟨x, hx, rfl⟩⟩
    have hupp : μ {ω | ∃ S, IsRevRAF Qn (fun x r => ω r x) S} ≤
        (Measure.pi fun _ : J (2 * (K + 2)) => ambientCoordLaw (fixedPoolParameter a (Fintype.card X)))
          {ω | ∃ x ∈ revClosure (Q _ 2) (Finset.univ.filter ω), K + 2 < (moleculeWord x).length} +
        (Fintype.card (Molecule (K + 2)) : ENNReal) * (c : ENNReal) * (toNNReal a : ENNReal) := by
      let E : Set (R → X → Prop) := {ω | ∃ x ∈ revClosure Qn (cat ω Finset.univ), K + 2 < molLength x}
      let JJ := ↥(binaryFood n (K + 2)) × ↥(Finset.univ.filter fun r => RevSeedReaction Qn r)
      have hs : {ω : R → X → Prop | ∃ S, IsRevRAF Qn (fun x r => ω r x) S} ⊆ E ∪ ⋃ j : JJ, {ω | ω j.2.1 j.1.1} := fun ω ⟨S, hS⟩ =>
        if hE : ω ∈ E then Or.inl hE else Or.inr (by
          obtain ⟨r, hr, hsr⟩ : ∃ r ∈ S, RevSeedReaction Qn r := by
            by_contra hex; push Not at hex
            have hcl k : revClosureAt Qn S k = Qn.food := by
              induction k with
              | zero => rfl
              | succ k ih =>
                simp only [revClosureAt, ih, revClosureStep, Finset.union_eq_left]
                intro x hx; obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
                have ⟨h1, h2⟩ : ¬ Qn.lhs r ⊆ Qn.food ∧ ¬ Qn.rhs r ⊆ Qn.food := not_or.mp (hex r hr)
                simp [RevEnabledLhs, RevEnabledRhs, h1, h2] at hx
            obtain ⟨r, hr⟩ := hS.1; obtain ⟨k, hk⟩ := hS.2.1 r hr
            exact hex r hr (Or.inl fun x hx => hcl k ▸ hk (Finset.mem_union_left _ hx))
          obtain ⟨x, k, hx, hcat⟩ := hS.2.2 r hr
          have hx' : x ∈ revClosure Qn (cat ω Finset.univ) := mem_uf ⟨k,
            revClosureAt_mono_reactions Qn (fun s hs => let ⟨y, _, _, hy⟩ := hS.2.2 s hs; mem_uf ⟨y, Finset.mem_univ _, hy⟩) k hx⟩
          exact Set.mem_iUnion.mpr ⟨(⟨x, mem_uf (Nat.le_of_not_gt fun hl => hE ⟨x, hx', hl⟩)⟩, ⟨r, mem_uf hsr⟩), hcat⟩)
      have hcoord (j : JJ) : μ {ω | ω j.2.1 j.1.1} = (toNNReal a : ENNReal) := by
        rw [show {ω : R → X → Prop | ω j.2.1 j.1.1} =
            (({j.2.1} : Finset _) : Set _).pi fun _ => (({j.1.1} : Finset _) : Set _).pi fun _ => {True} by ext; simp,
          show μ = Measure.pi fun _ : R => colLaw X a from rfl, Measure.pi_pi_finset, Finset.prod_singleton, colLaw, Measure.pi_pi_finset]
        simp [ambientCoordLaw]
      refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add
        (by rw [hpool_stat Finset.univ (fun A => ∃ x ∈ revClosure Qn A, K + 2 < molLength x), Finset.card_univ]; exact hcap)
        ((measure_iUnion_fintype_le _ _).trans ?_)))
      simp only [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast (show Fintype.card JJ ≤ Fintype.card (Molecule (K + 2)) * c by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
        exact Nat.mul_le_mul (binaryFood_card_le_cutoff n (K + 2)) (hgate n))) _
    have hseed : (rationalEventProbability (J n) q (fun ω => splitSeedBool n L fun r => ω (proj n r)) : ℝ) =
        ((Measure.pi fun _ : J n => ambientCoordLaw (rationalParameter q hq.le hq1))
          {ω | binaryFood n L ⊆ revClosure (Q n 2) (Finset.univ.filter ω)}).toReal := by
      rw [← rationalEventProbability_correct _ q hq.le hq1]; congr 2; ext ω
      simp only [Set.mem_ofPred_eq, splitSeedBool, decide_eq_true_eq, hcomp]
    have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, by simp [hm.ne']⟩) hlow
    rw [ENNReal.toReal_add (measure_ne_top _ _) (by simp [hm.ne']), ← hseed, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at hl
    have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, by finiteness⟩) hupp
    rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness), ← hpe (Fintype.card (Molecule n)),
      ← heval _ (hpb _).1 (hpb _).2 K] at hu
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal, coe_toNNReal] at hu
    rw [show (a : ℝ) = (p : ℝ) from rfl] at hu
    have hprof := henc s hs hs1 ε hε; dsimp only at hprof
    rw [rationalIntervalError]; push_cast
    exact abs_le.mpr ⟨neg_le.mp (le_trans (by linarith) (le_max_right _ _)), le_trans (by linarith) (le_max_left _ _)⟩
  · rw [closure_eq_fullClosure] at hx
    induction k with
    | zero => exact ⟨∅, .nil, rfl, Finset.empty_subset _⟩
    | succ k ih =>
      obtain ⟨T, hT, hcard, hTS⟩ := ih ((Nat.pow_le_pow_right (by omega) (by omega)).trans_lt hlen)
      let C := fullClosure (Q N 2) T
      have hnot : x ∉ C := fun h => by have := hsparse N T x (closure_eq_fullClosure (Q N 2) T ▸ h); rw [hcard] at this; omega
      have hfixed : revClosureStep (Q N 2) T C = C := Finset.Subset.antisymm
        (fun y hy => show y ∈ fullClosure (Q N 2) T from closure_eq_fullClosure (Q N 2) T ▸ mem_uf ⟨Fintype.card (Molecule N) + 1, hy⟩)
        Finset.subset_union_left
      obtain ⟨r, hr, hgrow⟩ : ∃ r ∈ S', revClosureStep (Q N 2) {r} C ≠ C := by
        by_contra h; push Not at h; apply hnot
        suffices ∀ j, revClosureAt (Q N 2) S' j ⊆ C from this _ hx
        intro j; induction j with
        | zero => exact revClosureAt_mono_stage (Q N 2) T (Nat.zero_le _)
        | succ _ ihj =>
          intro y hy
          rcases Finset.mem_union.mp (revClosureStep_mono (Q N 2) Finset.Subset.rfl ihj hy) with hy | hy
          · exact hy
          · obtain ⟨r, hr, hy⟩ := Finset.mem_biUnion.mp hy
            exact h r hr ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_singleton_self _, hy⟩)
      have hrT : r ∉ T := fun hrT => hgrow (Finset.Subset.antisymm
        ((revClosureStep_mono (Q N 2) (Finset.singleton_subset_iff.mpr hrT) Finset.Subset.rfl).trans hfixed.subset)
        Finset.subset_union_left)
      exact ⟨insert r T, .step hT hr hrT hgrow, by rw [Finset.card_insert_of_notMem hrT, hcard], Finset.insert_subset hr hTS⟩

end RAFCriticalWindowQuantitative
