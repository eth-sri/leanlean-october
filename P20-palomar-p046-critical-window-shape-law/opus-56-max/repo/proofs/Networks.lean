import proofs.Percolation

noncomputable section

open Finset MeasureTheory ProbabilityTheory unitInterval HordijkSteelThreshold RAF.Concrete RAF.Polymer
  RAFCriticalWindowQuantitative RAFEmergenceApprox.Generic Classical

/-- the number with binary digits `w`, first digit most significant -/
@[grind] def code : List Bool → ℕ
  | [] => 0
  | b :: w => code w + if b then 2 ^ w.length else 0

/-- the last `L` binary digits of `x` -/
@[grind] def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, x => if x < 2 ^ L then false :: bits L x else true :: bits L (x - 2 ^ L)

@[simp, grind =] lemma bits_len : (bits L x).length = L := by
  induction L generalizing x with grind

lemma code_bits (h : x < 2 ^ L) : code (bits L x) = x := by
  induction L generalizing x with grind

lemma code_append (u v) : code (u ++ v) = code v + 2 ^ v.length * code u := by
  induction u with grind

lemma code_lt w : code w < 2 ^ w.length := by
  induction w with grind

lemma code_inj {u v} (h : u.length = v.length) (h' : code u = code v) : u = v := by
  induction u generalizing v with cases v with grind [code_lt]

/-- the binary word of a molecule -/
def word (x : Molecule n) := bits (molLength x) x.2

@[simp, grind =] lemma word_len (x : Molecule n) : (word x).length = molLength x := bits_len

lemma word_code (x : Molecule n) : code (word x) = x.2 := code_bits x.2.2

/-- the mark that opens the reaction joining the two factors -/
abbrev mark (p : Molecule n × Molecule n) : Mark := (word p.1 ++ word p.2, (word p.1).length)

@[grind .] lemma mol_le (x : Molecule n) : molLength x ≤ n := x.1.2

@[grind .] lemma word_ne (x : Molecule n) : word x ≠ [] := List.length_pos_iff.1 (by simp [molLength])

@[grind inj] lemma word_inj : Function.Injective (@word n) := fun ⟨i, x⟩ ⟨j, y⟩ h => by
  have h1 := word_len ⟨i, x⟩
  have h2 := word_code ⟨i, x⟩
  simp_all [word_code, molLength, Fin.val_inj]
  subst h1
  grind

lemma word_surj n (h : w ≠ []) (hn : w.length ≤ n) : ∃ x : Molecule n, word x = w :=
  match w with
  | b :: w => ⟨⟨⟨w.length, hn⟩, ⟨_, code_lt (b :: w)⟩⟩, code_inj (word_len _) (word_code _)⟩

lemma word_concat (u v : Molecule n) h : word (concatMolecule u v h) = word u ++ word v :=
  code_inj (by grind [molLength, concatMolecule, moleculeOfCode]) (by simp only [code_append, word_code, word_len]; rfl)

@[grind =] lemma len_add (r : Reaction n) : molLength (reactionProduct r) = molLength (reactionLeft r) + molLength (reactionRight r) := by
  rw [molLength_reactionLeft, molLength_reactionRight, reaction_length_add]
  rfl

@[grind =] lemma word_product (r : Reaction n) : word (reactionProduct r) = word (reactionLeft r) ++ word (reactionRight r) :=
  code_inj (by grind) (by simp only [code_append, word_code, word_len, molLength_reactionRight]; exact (Nat.mod_add_div _ _).symm)

lemma exists_reaction n (hu : u ≠ []) (hv : v ≠ []) (h : (u ++ v).length ≤ n) : ∃ r : Reaction n, word (reactionLeft r) = u ∧ word (reactionRight r) = v := by
  obtain ⟨⟨k, x⟩, hx⟩ := word_surj n (by simp [hu]) h
  have := word_len ⟨k, x⟩
  match u with
  | a :: u =>
    have := List.length_pos_iff.2 hv
    exact ⟨⟨k, x, ⟨u.length, by grind [molLength]⟩⟩, List.append_inj ((word_product _).symm.trans hx) (by simp; rfl)⟩

variable {M R X : Type*} [DecidableEq M] (Q : ReversibleCRS M R) {S T : Finset R} {A : Finset M}
  {ω : R → M → Prop} {ι : R → Mark} {a p q : I}

attribute [grind =] fullClosure

/-- a set closed under the reactions of `S` -/
abbrev Closed (S : Finset R) (A : Finset M) := ∀ r ∈ S, Q.lhs r ⊆ A ↔ Q.rhs r ⊆ A

lemma step_eq : revClosureStep Q S A = A ↔ Closed Q S A := by
  grind [revClosureStep, RevEnabledLhs, RevEnabledRhs]

lemma least (h0 : Q.food ⊆ A) (h : Closed Q S A) k : revClosureAt Q S k ⊆ A := by
  induction k with grind [revClosureAt, revClosureStep, RevEnabledLhs, RevEnabledRhs]

lemma mono : Monotone (revClosureAt Q S) := monotone_nat_of_le_succ fun _ => subset_union_left

variable [Fintype M]

@[grind .] lemma base : Q.food ⊆ fullClosure Q S := mono Q (Nat.zero_le _)

@[grind .] lemma closed S : Closed Q S (fullClosure Q S) :=
  (step_eq Q).1 (eq_of_subset_of_card_le subset_union_left (Nat.stabilises_of_monotone (card_mono.comp (mono Q)) (fun _ => card_le_univ _)
    (fun _ h => congrArg (card ∘ revClosureStep Q S) (eq_of_subset_of_card_le subset_union_left h.ge)) (Nat.le_succ _)).le).symm

lemma mem_full : x ∈ fullClosure Q S ↔ ∃ k, x ∈ revClosureAt Q S k :=
  ⟨fun h => ⟨_, h⟩, fun ⟨k, h⟩ => least Q (base Q) (closed Q _) k h⟩

lemma full_mono (h : S ⊆ T) : fullClosure Q S ⊆ fullClosure Q T := least Q (base Q) (by grind) _

/-- the size of the smallest set of the chain `C` containing `x` -/
def size (C : ℕ → Finset M) x := #{y | ∀ t, x ∈ C t → y ∈ C t}

/-- an enumeration that starts with the small sets of the chain `C` -/
def num (C : ℕ → Finset M) := (Fintype.equivFin M).trans (Tuple.sort (size C ∘ (Fintype.equivFin M).symm)).symm

lemma num_lt {C : ℕ → Finset M} (hC : Antitone C) t x : num C x < #(C t) ↔ x ∈ C t := by
  have hD x : size C x ≤ #(C t) ↔ x ∈ C t := by
    have h1 s := (le_total s t).imp (@hC s t) (@hC t s)
    have h2 s := @card_le_card _ s (C t)
    have := @card_le_card _ (insert x (C t)) {y | ∀ t, x ∈ C t → y ∈ C t}
    grind [size]
  have h := Tuple.lt_card_le_iff_apply_le_of_monotone (j := num C x) (a := #(C t)) (Tuple.monotone_sort (size C ∘ (Fintype.equivFin M).symm))
  rw [card_equiv (t := C t) (num C).symm (by simp [num, hD])] at h
  simpa [num, hD] using h

variable [Fintype R]

/-- the finite set of open indices -/
def opn (η : R → Prop) : Finset R := {r | η r}

/-- reactions catalysed by some molecule of `C` -/
def act (ω : R → X → Prop) (C : Finset X) := opn fun r => ∃ x ∈ C, ω r x

@[grind =] lemma mem_act {ω : R → X → Prop} : r ∈ act ω C ↔ ∃ x ∈ C, ω r x := by simp [act, opn]

variable [Fintype X]

instance : IsProbabilityMeasure (law (X := X) fun _ : R => p) := by
  unfold law colLaw
  infer_instance

def hasRAF := {ω : R → M → Prop | ∃ S, IsRevRAF Q (fun x r => ω r x) S}

lemma seed_of (h : ω ∈ hasRAF Q) : ∃ r, RevSeedReaction Q r ∧ ∃ x ∈ fullClosure Q (act ω univ), ω r x := by
  obtain ⟨S, ⟨r₀, h₀⟩, h1, h2⟩ := h
  by_contra! hn
  have h3 : S ⊆ act ω univ := by grind [RevReflexivelyAutocatalytic]
  have h4 r (hr : r ∈ S) : ¬ RevSeedReaction Q r := fun h => by
    obtain ⟨x, k, hx, ho⟩ := h2 r hr
    exact hn r h x (full_mono Q h3 ((mem_full Q).2 ⟨k, hx⟩)) ho
  obtain ⟨k, hk⟩ := h1 r₀ h₀
  have := least Q (S := S) subset_rfl (by grind [RevSeedReaction]) k
  grind [RevSeedReaction]

/-- the RAF probability is at least the probability that the reactions catalysed by `k` anonymous
molecules generate at least `k` molecules -/
theorem raf_lower (hk : #Q.food < k) : (law (X := Fin (Fintype.card M)) fun _ : R => p) {ω | k ≤ #(fullClosure Q (act ω {i | i.val < k}))} ≤
    (law fun _ : R => p) (hasRAF Q) := by
  let G (ω : R → Fin (Fintype.card M) → Prop) i := fullClosure Q (act ω {x | x.val < i})
  have hG ω : Monotone (G ω) := fun i j h => full_mono Q (by grind)
  let F ω : ℕ → Finset M := Nat.rec univ fun _ C => G ω #C
  have hF ω : Antitone (F ω) := antitone_nat_of_succ_le fun t => by
    induction t with
    | zero => exact subset_univ _
    | succ t ih => exact hG ω (card_le_card ih)
  let Ψ (ω : R → Fin (Fintype.card M) → Prop) r x := ω r (num (F ω) x)
  have hF' ω t : F ω (t + 1) = fullClosure Q (act (Ψ ω) (F ω t)) := congrArg (fullClosure Q) (by
    ext r
    simp [mem_act, (num (F ω)).surjective.exists, ← num_lt (hF ω), Ψ]
    rfl)
  have hinj : Function.Injective Ψ := fun ω ω' h => by
    have h1 : F ω = F ω' := funext fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [hF', hF', h, ih]
    ext r x
    simpa [Ψ, h1] using congrFun₂ h r ((num (F ω)).symm x)
  have hμ ω : (law fun _ : R => p) {ω} = (law fun _ : R => p) {Ψ ω} := by
    simp only [law, colLaw, Measure.pi_singleton]
    exact prod_congr rfl fun r _ => (Equiv.prod_comp (num (F ω)) fun i => ambientCoordLaw p {ω r i}).symm
  rw [← coe_filter_univ, ← sum_measure_singleton, sum_congr rfl fun ω _ => hμ ω, ← sum_image (f := fun η => (law fun _ : R => p) {η}) hinj.injOn, sum_measure_singleton, coe_image, coe_filter_univ]
  refine measure_mono ?_
  rintro _ ⟨ω, hω, rfl⟩
  have h1 t : k ≤ #(F ω t) := by
    induction t with
    | zero => exact hω.trans (card_le_univ _)
    | succ t ih => exact hω.trans (card_le_card (hG ω ih))
  obtain ⟨t, ht⟩ := WellFoundedLT.antitone_chain_condition (hF ω)
  let S := act (Ψ ω) (F ω t)
  let T := {r ∈ S | Q.lhs r ⊆ fullClosure Q S}
  have h3 := closed Q S
  have h4 := closed Q T
  have hT := full_mono Q (filter_subset _ _ : T ⊆ S)
  have e : fullClosure Q S = fullClosure Q T := (least Q (base Q) (by grind) _).antisymm hT
  have h2 : F ω t = fullClosure Q T := (ht (t + 1) (Nat.le_succ t)).trans ((hF' ω t).trans e)
  refine ⟨T, ?_, fun r hr => ⟨Fintype.card M, by grind⟩, fun r hr => ?_⟩
  · by_contra hn
    exact (hk.trans_le (h1 t)).not_ge (card_le_card (h2 ▸ least Q subset_rfl (by grind) _))
  · obtain ⟨x, hx, ho⟩ := mem_act.1 (mem_filter.1 hr).1
    exact ⟨x, _, h2 ▸ hx, ho⟩

/-- a finite event of the infinite field, in terms of independent copies of a random truth value -/
lemma push {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Prop} (hf : Measurable f)
    (h : μ {x | ¬ f x} = .ofReal (1 - a)) (hι : ι.Injective) (E : (R → Prop) → Prop) :
    infiniteSplitPi a {ω | E fun j => ω (ι j)} = Measure.infinitePi (fun _ : R => μ) {x | E fun j => f (x j)} := by
  have := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 ‹IsProbabilityMeasure μ›
  have h1 (ν : Measure Prop) [IsProbabilityMeasure ν] : ν {True} = 1 - ν {False} := by
    rw [← prob_compl_eq_one_sub .of_discrete]
    congr!
    simp
  have h2 : μ.map f {False} = ambientCoordLaw a {False} := by
    rw [Measure.map_apply hf .of_discrete, law_false, ← h]
    simp
  have h3 : ambientCoordLaw a = μ.map f := Measure.ext_of_singleton fun p => by by_cases p <;> simp [*]
  have hE : MeasurableSet {η | E η} := (Set.toFinite _).measurableSet
  calc _ = (infiniteSplitPi a).map (fun ω j => ω (ι j)) {η | E η} := (Measure.map_apply (by fun_prop) hE).symm
    _ = (Measure.infinitePi fun _ => μ).map (fun x j => f (x j)) {η | E η} := by
      rw [infiniteSplitPi, Measure.map_infinitePi_infinitePi_of_inj hι, Measure.infinitePi_map_pi _ fun _ => hf, h3]
    _ = _ := Measure.map_apply (by fun_prop) hE

lemma pool_mem {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) k : 0 ≤ rationalPool p k ∧ rationalPool p k ≤ 1 := by
  grind [rationalPool, pow_le_one₀, pow_nonneg]

/-- the reactions catalysed by a fixed pool are independent -/
lemma pool (hι : ι.Injective) (C : Finset X) {p : ℚ} hp hp1 (E : Finset R → Prop) : (law fun _ : R => rationalParameter p hp hp1) {ω | E (act ω C)} =
    infiniteSplitPi (rationalParameter _ (pool_mem hp hp1 #C).1 (pool_mem hp hp1 #C).2) {ω | E (opn fun j => ω (ι j))} := by
  rw [push (μ := Measure.infinitePi fun _ : X => ambientCoordLaw (rationalParameter p hp hp1)) (f := fun v => ∃ x ∈ C, v x) (measurable_of_finite _) ?_ hι fun η => E (opn η)]
  · simp only [law, colLaw, ← Measure.infinitePi_eq_pi]
    rfl
  · have := marks (rationalParameter p hp hp1) C {False}
    rify at hp1
    simp_all [law_false, rationalParameter, rationalPool, ENNReal.ofReal_pow]

/-- raising the openness can only help an increasing event -/
lemma openness_mono (hι : ι.Injective) (h : q ≤ a) {E : Finset R → Prop} (hE : Monotone E) :
    infiniteSplitPi q {ω | E (opn fun j => ω (ι j))} ≤ infiniteSplitPi a {ω | E (opn fun j => ω (ι j))} := by
  have e (a : I) := push (μ := volume) (f := (· ≤ a)) (measurableSet_setOfPred.1 measurableSet_Iic) (by simp; exact unitInterval.volume_Ioi a) hι fun η => E (opn η)
  rw [e, e]
  exact measure_mono fun u hu => hE (monotone_filter_right _ fun j _ hj => hj.trans h) hu

lemma rat [DecidableEq R] (hι : ι.Injective) {q : ℚ} (h0 h1) (ev : (R → Bool) → Bool) :
    (rationalEventProbability R q ev : ℝ) = (infiniteSplitPi (rationalParameter q h0 h1)).real {ω | ev fun j => decide (ω (ι j))} := by
  rw [Measure.real, push (μ := bernoulliMeasure true false (rationalParameter q h0 h1)) (f := (· = true)) .of_discrete (by simp [← law_false, ambientCoordLaw]) hι fun η => ev fun j => decide (η j)]
  simp only [Bool.decide_eq_true]
  rw [← coe_filter_univ, ← Measure.real, ← sum_measureReal_singleton, rationalEventProbability, ← sum_filter]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [Measure.real, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
  refine prod_congr rfl fun j _ => ?_
  cases b j <;> simp [rationalParameter]

/-- the two-part catalysis sample is one family of independent marks -/
lemma split_source (hn : 4 ≤ n) (a : I) : splitCatalyticProbability n a = law (fun _ => a) (hasRAF (binaryPolymerCRS n 2)) := by
  have : Nonempty (Reaction n) := ⟨⟨⟨1, by omega⟩, 0, 0⟩⟩
  have h : catalysisP n (a * Fintype.card (Reaction n) / n) = a := Subtype.ext (by
    have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h2 : (Fintype.card (Reaction n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [catalysisP, rawCatalysisP, div_mul_cancel₀ _ h1, mul_div_cancel_right₀ _ h2, max_eq_right a.2.1, min_eq_right a.2.2])
  let T (ω : CatalysisSample n) r x := catalysisOf ω x r
  have hT : Measurable T := measurable_of_finite _
  rw [splitCatalyticProbability, uniformCatalysisMeasure, h]
  refine (Measure.map_apply hT (Set.toFinite (hasRAF _)).measurableSet).symm.trans (DFunLike.congr_fun (Measure.ext_of_singleton fun b => ?_) _)
  have e : T ⁻¹' {b} = {s | (· ∈ s) = fun z => b z.2 z.1} ×ˢ {s | (· ∈ s) = fun z => b z.2 z.1} := by
    ext ω
    simp only [T, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_prod, Set.mem_ofPred_eq, Prod.forall, Subtype.forall]
    grind [catalysisOf]
  have h1 {R : Type} [Fintype R] (b : R → Prop) : setBernoulli .univ a {s | (· ∈ s) = b} = ∏ z, ambientCoordLaw a {b z} := by
    rw [setBernoulli_apply']
    exact Measure.infinitePi_singleton_of_fintype (fun _ => ambientCoordLaw a) b
  rw [Measure.map_apply hT (.singleton _), e, Measure.prod_prod, h1, h1]
  simp only [law, colLaw, Measure.pi_singleton, Fintype.prod_prod_type_right]
  exact Fintype.prod_subtype_mul_prod_subtype _ fun r => ∏ x, ambientCoordLaw a {b r x}
