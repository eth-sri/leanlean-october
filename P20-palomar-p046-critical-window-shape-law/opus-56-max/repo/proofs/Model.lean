import proofs.Networks

open Finset MeasureTheory ProbabilityTheory unitInterval HordijkSteelThreshold RAF.Concrete RAF.Polymer
  RAFCriticalWindowQuantitative RAFEmergenceApprox.Generic RAFReactionQuotient Classical

/-- a family of reaction networks on words whose channels read independent marks through `c`; words of length `2 k` suffice as seeds -/
structure Model (c : Mark → Mark) (J : ℕ → Type) [∀ n, Fintype (J n)] (Q : ∀ n, ReversibleCRS (Molecule n) (J n))
    (π : ∀ n, Reaction n → J n) (k : ∀ q : ℚ, 0 < q → q ≤ 1 → ℕ → ℕ) where
  ok : Local c
  ι n : J n → Mark
  inj n : (ι n).Injective
  surj n : (π n).Surjective
  food n : (Q n).food = binaryFood n 2
  lhs n r : (Q n).lhs (π n r) = {reactionLeft r, reactionRight r}
  rhs n r : (Q n).rhs (π n r) = {reactionProduct r}
  read n r : ι n (π n r) = c (mark (reactionLeft r, reactionRight r))
  bad (q : ℚ) hq hq1 (a : I) : q ≤ (a : ℝ) → ∀ m x, 0 < k q hq hq1 m ∧ m * infiniteSplitPi a (Bad c x (2 * k q hq hq1 m)) ≤ .ofReal (1 / m)

variable {J} [∀ n, Fintype (J n)] {Q π} (X : Model c J Q π k) {a p : I} {n : ℕ} {q : ℚ}

lemma gen_ne (h : Gen c L n ω w) : w ≠ [] := by
  induction h with simp_all

def cap (k : ∀ q : ℚ, 0 < q → q ≤ 1 → ℕ → ℕ) q hq hq1 ε hε := recordCap (10 * k q hq hq1 (precisionIndex ε)) (recordIndex q hq hq1 (10 * k q hq hq1 (precisionIndex ε)) ε hε)

noncomputable def splitModel : Model id Reaction (fun n => binaryPolymerCRS n 2) (fun _ => id) seedIndex where
  ok _ := ⟨rfl, le_max_right _ _⟩
  ι _ r := (word (reactionProduct r), molLength (reactionLeft r))
  inj n := fun ⟨i, x, k⟩ ⟨j, y, l⟩ h => by
    cases word_inj (Prod.mk.inj h).1
    have : k = l := Fin.ext (Nat.succ_injective (Prod.mk.inj h).2)
    grind
  surj _ := Function.surjective_id
  food _ := rfl
  lhs _ _ := rfl
  rhs _ _ := rfl
  read _ _ := by grind
  bad q hq hq1 a h := bad hq hq1 fun K => by
    have := pow_le_pow_left' (ENNReal.ofReal_le_ofReal (sub_le_sub_left h 1)) #K
    simpa [infiniteSplitPi, ← law_false, ← marks] using this

/-- the exact rational escape probability -/
def escapeEval [∀ n, DecidableEq (J n)] (π : ∀ n, Reaction n → J n) (q : ℚ) (K : ℕ) : ℚ :=
  rationalEventProbability (J (2 * (K + 2))) q fun η => splitEscapeBool _ (K + 2) fun r => η (π _ r)

/-- the escape event in a finite network -/
lemma esc_iff' (hB : 2 ≤ B) : ω ∈ esc c B ↔ ∃ x : Molecule (2 * B), Gen c 2 (2 * B) ω (word x) ∧ B < molLength x := by
  rw [esc_iff hB]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨x, rfl⟩ := word_surj (2 * B) (gen_ne h) (by cases h with grind)
    grind
  · grind

lemma short_card n t : #(binaryFood n t) ≤ Fintype.card (Molecule t) :=
  card_le_card_of_forall_subsingleton (word · = word ·) (fun x hx => by
    simpa [eq_comm] using word_surj t (word_ne x) (by grind [binaryFood])) (by grind [Set.Subsingleton])

/-- the marks of the reactions whose factors are food -/
def seeds (c : Mark → Mark) := univ.image fun z : Molecule 2 × Molecule 2 => c (mark z)

namespace Model
include X

lemma clos ω {T : Finset (J n)} (hT : ∀ j, j ∈ T ↔ ω (X.ι n j)) (x : Molecule n) : x ∈ fullClosure (Q n) T ↔ Gen c 2 n ω (word x) := by
  have ho r : π n r ∈ T ↔ cut n (ω ∘ c) (mark (reactionLeft r, reactionRight r)) := by
    grind [X.read, mol_le (reactionProduct r)]
  have key r h := closed (Q n) _ _ ((ho r).2 h)
  simp only [X.lhs, X.rhs, insert_subset_iff, singleton_subset_iff] at key
  refine ⟨fun h => (mem_filter.1 (least _ (A := {x | Gen c 2 n ω (word x)}) (by grind [X.food, binaryFood]) (fun j hj => ?_) _ h)).2, fun h => ?_⟩
  · obtain ⟨r, rfl⟩ := X.surj n j
    have h := (ho r).1 hj
    simp [X.lhs, X.rhs, insert_subset_iff]
    grind
  generalize hw : word x = w at h
  induction h generalizing x with
  | food _ h => exact base _ (by grind [X.food, binaryFood])
  | ligate h1 h2 h =>
    obtain ⟨r, rfl, rfl⟩ := exists_reaction n (gen_ne h1) (gen_ne h2) (by grind)
    grind
  | left h1 h2 _ h | right h1 h2 _ h =>
    obtain ⟨r, rfl, rfl⟩ := exists_reaction n h1 h2 (by grind)
    grind

lemma length_le (S : Finset (J n)) : ∀ x ∈ fullClosure (Q n) S, molLength x ≤ 2 ^ (#S + 1) := by
  induction S using Finset.strongInduction with | H S ih =>
  by_contra! ⟨x, hx, hn⟩
  refine notMem_erase x univ (least (Q n) (S := S) (by grind [X.food, binaryFood, Nat.le_self_pow]) (fun j hj => ?_) _ hx)
  obtain ⟨r, rfl⟩ := X.surj n j
  have := ih _ (erase_ssubset hj)
  have := @least _ _ _ (Q n) S (fullClosure (Q n) (S.erase (π n r))) (base _)
  grind [X.lhs, X.rhs]

lemma hist [DecidableEq (J n)] {S : Finset (J n)} (hx : x ∈ fullClosure (Q n) S) k (hl : 2 ^ (k + 1) < molLength x) :
    ∃ T, ProductiveHistory (Q n) S k T ∧ #T = k ∧ T ⊆ S := by
  induction k with
  | zero => exact ⟨∅, .nil, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT, rfl, hTS⟩ := ih (by grind)
    by_contra! hn
    have h r hr hrT hc := hn (insert r T) (.step hT hr hrT hc)
    have := X.length_le T x
    have := @least _ _ _ (Q n) S (fullClosure (Q n) T) (base _)
    grind [step_eq]

lemma escape [∀ n, DecidableEq (J n)] (h0 h1) (K : ℕ) :
    escapeEval π q K = (infiniteSplitPi (rationalParameter q h0 h1)).real (esc c (K + 2)) := by
  rw [escapeEval, rat (X.inj _) h0 h1]
  congr with ω
  simp only [splitEscapeBool, decide_eq_true_eq]
  exact (exists_congr fun x => and_congr_left' (splitModel.clos (ω ∘ c) (by grind [X.read, splitModel]) x)).trans (esc_iff' (Nat.le_add_left 2 K)).symm

lemma power (a : I) r : infiniteSplitPi a (unb c) ≤ (Fintype.card (J (sparseWitnessCap r))).choose r * .ofReal a ^ r := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_biUnion_finset_le (powersetCard r univ) fun T => {ω | ∀ z ∈ T.image (X.ι (sparseWitnessCap r)), ω z ∈ ({True} : Set Prop)}).trans
    ((sum_le_card_nsmul _ _ (.ofReal a ^ r) fun T hT => ?_).trans_eq (by simp)))
  · obtain ⟨x, hx, hl⟩ := (esc_iff' (Nat.le_add_left 2 (2 ^ (r + 1)))).1 (hω _)
    obtain ⟨T, -, hc, hT⟩ := X.hist ((X.clos ω (T := opn fun j => ω (X.ι _ j)) (by simp [opn]) x).2 hx) r (by omega)
    exact Set.mem_iUnion₂.2 ⟨T, mem_powersetCard_univ.2 hc, forall_mem_image.2 fun j hj => eq_true (mem_filter.1 (hT hj)).2⟩
  · exact (marks a (T.image (X.ι _)) {True}).trans_le (by rw [law_true, card_image_of_injective _ (X.inj _), (mem_powersetCard.1 hT).2])

lemma card_seeds n : #{j | RevSeedReaction (Q n) j} ≤ #(seeds c) := by
  refine card_le_card_of_injOn (X.ι n) (fun j hj => ?_) (X.inj n).injOn
  obtain ⟨r, rfl⟩ := X.surj n j
  simp [RevSeedReaction, X.food, X.lhs, X.rhs, binaryFood, insert_subset_iff] at hj
  obtain ⟨u, hu⟩ := word_surj 2 (word_ne (reactionLeft r)) (by grind)
  obtain ⟨v, hv⟩ := word_surj 2 (word_ne (reactionRight r)) (by grind)
  exact mem_image.2 ⟨(u, v), mem_univ _, by grind [X.read]⟩

variable (hq : 0 < q) (hq1 : q ≤ 1)

lemma trunc {ε : ℚ} (hε : 0 < ε) (ha : q ≤ (a : ℝ)) :
    (infiniteSplitPi a (esc c (cap k q hq hq1 ε hε))).toReal ≤ (infiniteSplitPi a (unb c)).toReal + ε / 2 := by
  have hm : 4 / ε ≤ precisionIndex ε := Nat.ceil_le.1 (Nat.le_add_right _ 2)
  obtain ⟨hk, h1⟩ := X.bad q hq hq1 a ha (precisionIndex ε) fun _ => true
  replace h1 := (le_mul_of_one_le_left' (Nat.one_le_cast.2 (Nat.succ_pos _))).trans h1
  unfold cap
  generalize precisionIndex ε = m at *
  generalize k q hq hq1 m = k at *
  have h0 := (repair_ratio q hq hq1 (10 * k)).1
  obtain ⟨-, h2⟩ : geometricTest (1 - q ^ (10 * k + 1)) (2 ^ (10 * k + 1)) (ε / 4) (recordIndex q hq hq1 (10 * k) ε hε) := Nat.find_spec _
  generalize recordIndex q hq hq1 (10 * k) ε hε = r at *
  replace h2 := (le_mul_of_one_le_left (pow_nonneg h0 r) (one_le_pow₀ one_le_two)).trans h2
  have h3 := contract (a := a) X.ok hk r
  generalize recordCap (10 * k) r = B at *
  refine (ENNReal.toReal_le_add (c := .ofReal (ε / 4) + .ofReal (ε / 4)) ((measure_mono fun ω h => ?_).trans ((measure_union_le (unb c) (Bad c (fun _ => true) (2 * k) ∪ E c k B)).trans
    (add_le_add_right ((measure_union_le _ _).trans (add_le_add ?_ (h3.trans ?_))) _))) (by finiteness) (by finiteness)).trans_eq ?_
  · refine or_iff_not_imp_right.2 fun hn K => ?_
    have h1 := by_contra fun h' => hn (.inr ⟨h, h'⟩)
    refine ⟨_, ?_, gen_mono (fun _ h => h.1) (segs (n := 2 * B + K + 1) (fun h => hn (.inl h)) (fun s t hs ht => ?_) (K + 1) (by omega) 0 (by omega))⟩
    · grind
    · simpa [seg] using gen_mono (by grind) (h1 (t - s) (by grind))
  · rify at hm
    exact h1.trans (ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity) hm).trans_eq (by simp)))
  · rify at h0 h2 hq
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_pow h0, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow hq.le]
    gcongr
  · rw [← two_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
    ring

theorem profile [∀ n, DecidableEq (J n)] : ProfileGuarantees (fun a => infiniteSplitPi a (unb c)) (fun a K => infiniteSplitPi a (esc c K))
    (fun q hq hq1 ε hε => if h : q = 0 then (0, 0) else
      let e := escapeEval π q (cap k q (hq.lt_of_ne' h) hq1 ε hε - 2)
      (e - ε / 2, e))
    (cap k) (fun r => (Fintype.card (J (sparseWitnessCap r))).choose r) := by
  have hp (a : I) r : (infiniteSplitPi a (unb c)).toReal ≤ (Fintype.card (J (sparseWitnessCap r))).choose r * (a : ℝ) ^ r :=
    (ENNReal.toReal_mono (by finiteness) (X.power a r)).trans_eq (by simp [a.2.1])
  refine ⟨fun q hq hq1 ε hε => ?_, fun q hq hq1 ε hε a ha => X.trunc hq hq1 hε ha, hp, fun d ε hε => ?_⟩
  · obtain rfl | h := eq_or_ne q 0
    · have := hp (rationalParameter 0 hq hq1) 1
      simp_all [rationalParameter]
    · have h1 := X.escape hq hq1 (cap k q (hq.lt_of_ne' h) hq1 ε hε - 2)
      rw [Nat.sub_add_cancel (by exact two_le_cap _)] at h1
      simp only [h, dite_false, Rat.cast_sub, h1]
      refine ⟨?_, measureReal_mono fun ω hω => hω _, by linarith⟩
      push_cast
      exact sub_le_iff_le_add.2 (X.trunc _ hq1 hε le_rfl)
  · let C := (Fintype.card (J (sparseWitnessCap (d + 1)))).choose (d + 1)
    refine ⟨ε / (C + 1), by positivity, fun lam h0 h1 => (hp _ (d + 1)).trans_lt ?_⟩
    have h2 := pow_le_pow_left₀ (criticalOpenness lam h0).2.1 (sub_le_comm.1 (Real.one_sub_le_exp_neg lam)) (d + 1)
    have h3 := (lt_div_iff₀ (by positivity)).1 h1
    have := pow_pos h0 d
    rw [pow_succ lam] at h2
    nlinarith

/-- the comparison of a finite network with its survival profile -/
theorem source [∀ n, DecidableEq (J n)] {S e T C D} (H : ProfileGuarantees S e T C D) (hs : #(seeds c) = s) n m K (hm : 0 < m) p hp hp1 q hq hq1
    (hn : 6 < nearFullPoolSize n m) (hpool : q ≤ rationalPool p (nearFullPoolSize n m)) t ht ht1 ε hε :
    |(law (fun _ : J n => rationalParameter p hp hp1) (hasRAF (Q n))).toReal - (S (rationalParameter t ht ht1)).toReal| ≤ rationalIntervalError
      (rationalEventProbability (J n) q (fun η => splitSeedBool n (10 * k q hq hq1 m) fun r => η (π n r)) - 1 / m,
        escapeEval π (rationalPool p (Fintype.card (Molecule n))) K + Fintype.card (Molecule (K + 2)) * s * p) (T t ht ht1 ε hε) := by
  have hv := H.enclosure t ht ht1 ε hε
  rw [rationalIntervalError, Rat.cast_max]
  push_cast
  refine abs_sub_le_iff.2 ⟨le_max_of_le_left (sub_le_sub ?_ hv.1), le_max_of_le_right (sub_le_sub hv.2.1 (sub_le_iff_le_add.2 ?_))⟩
  · rw [X.escape (pool_mem hp hp1 _).1 (pool_mem hp hp1 _).2, ← hs]
    have h1 (z : Molecule n × J n) : (law fun _ : J n => rationalParameter p hp hp1).real {ω | z.2 ∈ act ω {z.1}} = p := by
      have := pool (X.inj n) {z.1} hp hp1 (z.2 ∈ ·)
      have := marks (rationalParameter p hp hp1) {X.ι n z.2} {True}
      simp_all [Measure.real, opn, law_true, infiniteSplitPi, rationalPool, rationalParameter]
    refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le {ω | ∃ x ∈ fullClosure (Q n) (act ω univ), K + 2 < molLength x}
      (⋃ z ∈ binaryFood n (K + 2) ×ˢ ({j | RevSeedReaction (Q n) j} : Finset (J n)), {ω | z.2 ∈ act ω {z.1}})).trans (add_le_add
      (ENNReal.toReal_mono (measure_ne_top _ _) ((pool (X.inj n) univ hp hp1 fun S => ∃ x ∈ fullClosure (Q n) S, K + 2 < molLength x).trans_le (measure_mono ?_)))
      ((measureReal_biUnion_finset_le _ _).trans ?_)))
    · obtain ⟨r, hr, x, hx, ho⟩ := seed_of _ hω
      refine or_iff_not_imp_left.2 fun hl => Set.mem_iUnion₂.2 ⟨(x, r), ?_, mem_act.2 ⟨x, by simp [ho]⟩⟩
      grind [binaryFood]
    · rintro ω ⟨x, hx, hl⟩
      exact ⟨word x, by simpa, gen_mono (fun _ h => h.1) ((X.clos ω (by simp [opn]) x).1 hx)⟩
    · have := Nat.mul_le_mul (short_card n (K + 2)) (X.card_seeds n)
      simp only [h1, sum_const, card_product, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (Rat.cast_nonneg.2 hp)
  · have hB w := (X.bad q hq hq1 (rationalParameter q hq.le hq1) le_rfl m w).2
    generalize k q hq hq1 m = k at *
    let B (x : Molecule n) := Bad c (word x).getI (2 * k)
    have hD x : MeasurableSet (B x) := by unfold B Bad; measurability
    have hM : nearFullPoolSize n m ≤ Fintype.card (Molecule n) := by grw [nearFullPoolSize, Nat.sub_le, Nat.mul_div_le]
    rw [rat (X.inj n) hq.le hq1, ← ENNReal.toReal_ofReal (by simp : (0 : ℝ) ≤ 1 / m)]
    refine ENNReal.toReal_le_add ((measure_mono fun ω hω => ?_).trans ((measure_union_le {ω | nearFullPoolSize n m ≤ #(fullClosure (Q n) (opn fun j => ω (X.ι n j)))}
      {ω | (Fintype.card (Molecule n) : ENNReal) ≤ ∑ x, (B x).indicator (fun _ => (m : ENNReal)) ω}).trans (add_le_add ?_ ?_))) (by finiteness) (by finiteness)
    · refine or_iff_not_imp_left.2 fun h => ?_
      have hω w (h1 : w ≠ []) (h2 : w.length ≤ 2 * k) (h3 : w.length ≤ n) : Gen c 2 n ω w := by
        obtain ⟨y, rfl⟩ := word_surj n h1 h3
        exact (splitModel.clos (ω ∘ c) (by grind [X.read, splitModel]) y).1 (of_decide_eq_true hω (by grind [binaryFood]))
      have h4 {w} (hw : Gen c (2 * k) n ω w) : w.length ≤ n → Gen c 2 n ω w := by
        clear * - hω hw
        induction hw with grind
      have h2 := card_le_card (s := {x | ω ∉ B x}) (t := fullClosure (Q n) (opn fun j => ω (X.ι n j))) fun x hx =>
        (X.clos ω (by simp [opn]) x).2 (h4 (by_contra fun h => (mem_filter.1 hx).2 (dense (word_ne x) (by grind) h)) (by grind))
      have h3 := card_filter_add_card_filter_not (s := univ) (ω ∈ B ·)
      clear * - hm h h2 h3
      simp only [Set.mem_ofPred_eq, not_le, card_univ, nearFullPoolSize, Set.indicator_apply, sum_ite, sum_const, nsmul_eq_mul] at *
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have := Nat.mul_div_le (Fintype.card (Molecule n)) (m + 1)
      norm_cast
      simp at *
      nlinarith
    · have hC : #{i : Fin (Fintype.card (Molecule n)) | i.val < nearFullPoolSize n m} = nearFullPoolSize n m := by rw [Fin.card_filter_val_lt, min_eq_right hM]
      rw [← hC] at hpool
      let G S := nearFullPoolSize n m ≤ #(fullClosure (Q n) S)
      refine (openness_mono (E := G) (X.inj n) ?_ fun S T h hS => hS.trans (card_le_card (full_mono _ h))).trans
        ((pool (X.inj n) {i : Fin (Fintype.card (Molecule n)) | i.val < nearFullPoolSize n m} hp hp1 G).symm.trans_le (raf_lower (Q n) ?_))
      · exact (Rat.cast_le (K := ℝ)).2 hpool
      · rw [X.food]
        exact (short_card n 2).trans_lt hn
    · refine (meas_ge_le_lintegral_div (by measurability) (by simpa using (pos_of_gt (hn.trans_le hM)).ne') (by simp)).trans (ENNReal.div_le_of_le_mul ?_)
      rw [lintegral_finsetSum _ (by measurability)]
      simp only [lintegral_indicator_const (hD _)]
      exact (sum_le_card_nsmul _ _ _ fun x _ => hB _).trans (by simp [mul_comm])
