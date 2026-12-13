module

public import proofs.RAFCriticalWindowQuantitative.Main

@[expose] public section

namespace RAFCriticalWindowQuantitative
open Classical MeasureTheory ProbabilityTheory HordijkSteelThreshold RAFReactionQuotient RAFEmergenceApprox.Generic
open unitInterval RAF RAF.Polymer RAF.Concrete OverlapCorrectedRAF.Source

structure ProfileGuarantees (S : I → ENNReal) (escape : I → ℕ → ENNReal)
    (evaluate : (q : ℚ) → 0 ≤ q → q ≤ 1 → (ε : ℚ) → 0 < ε → ℚ × ℚ)
    (cap : (q : ℚ) → 0 < q → q ≤ 1 → (ε : ℚ) → 0 < ε → ℕ)
    (coefficient : ℕ → ℕ) : Prop where
  enclosure : ∀ q hq hq1 ε hε,
    let v := evaluate q hq hq1 ε hε
    (v.1 : ℝ) ≤ (S (rationalParameter q hq hq1)).toReal ∧
      (S (rationalParameter q hq hq1)).toReal ≤ (v.2 : ℝ) ∧ v.2 - v.1 < ε
  uniform_error : ∀ q hq hq1 ε hε a, rationalParameter q (le_of_lt hq) hq1 ≤ a →
    (escape a (cap q hq hq1 ε hε)).toReal ≤ (S a).toReal + (ε : ℝ) / 2
  power_bound : ∀ a r, (S a).toReal ≤ (coefficient r : ℝ) * (a : ℝ) ^ r
  intensity_flatness : ∀ d ε, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ lam : ℝ, ∀ hlam : 0 < lam, lam < δ → (S (criticalOpenness lam hlam)).toReal < ε * lam ^ d

def SourceGuarantees : Prop :=
  (∀ n m K, ∀ _hn : 4 ≤ n, ∀ _hm : 0 < m,
    ∀ p hp hp1 q hq hq1, ∀ _hk : 6 < nearFullPoolSize n m,
    ∀ _hpool : q ≤ rationalPool p (nearFullPoolSize n m),
    ∀ s hs hs1 ε hε,
    |(splitCatalyticProbability n (rationalParameter p hp hp1)).toReal -
      (staticSurvival (rationalParameter s hs hs1)).toReal| ≤
      (rationalIntervalError (splitSourceInterval n m K p q hq hq1)
        (splitTotalInterval s hs hs1 ε hε) : ℝ)) ∧
  (∀ n m K, ∀ _hn : 0 < n, ∀ _hm : 0 < m,
    ∀ p hp hp1 q hq hq1, ∀ _hk : 6 < nearFullPoolSize n m,
    ∀ _hpool : q ≤ rationalPool p (nearFullPoolSize n m),
    ∀ s hs hs1 ε hε,
    |(quotientRAFProbability n (rationalParameter p hp hp1)).toReal -
      (quotientSurvival (rationalParameter s hs hs1)).toReal| ≤
      (rationalIntervalError (quotientSourceInterval n m K p q hq hq1)
        (quotientTotalInterval s hs hs1 ε hε) : ℝ))

theorem quantitative_critical_window_resolution :
    ProfileGuarantees staticSurvival splitEscapeProbability
      splitTotalInterval splitEvaluationCap splitSparseCoefficient ∧
    ProfileGuarantees quotientSurvival quotientEscapeProbability
      quotientTotalInterval quotientEvaluationCap quotientSparseCoefficient ∧
    SourceGuarantees ∧
    (∀ N k S x, x ∈ temporaryReactionClosure (N := N) 2 S → 2 ^ (k + 1) < molLength x →
      ∃ T, ProductiveHistory (binaryPolymerCRS N 2) S k T ∧ T.card = k ∧ T ⊆ S) ∧
    (∀ N k S x, x ∈ quotientClosure N 2 S → 2 ^ (k + 1) < molLength x →
      ∃ T, ProductiveHistory (repositoryCRS N 2) S k T ∧ T.card = k ∧ T ⊆ S) ∧
    (∀ a : I, (a : ℝ) ≤ 1 / 10 ^ 20 → (staticSurvival a).toReal < 8 / 10 ^ 26) := by
  have ⟨hSe, hSu, hSp, hSf, hSsrc, hShist⟩ := model_bundle_of (J := Reaction) binaryPolymerCRS
    (fun _ => reactionLeft) (fun _ => reactionRight) (fun _ => reactionProduct)
    (fun _ => id) (fun _ => literalSplitCoordinate) id staticSurvival
    (fun q hq hq1 m => 10 * seedIndex q hq hq1 m) 36 (fun _ _ => rfl)
    (fun _ r => by simp [molLength_reactionProduct, reaction_length_add]) literalSplitCoordinate_injective
    (fun _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun a => by
      have hm : MeasurableSet {field | ReversibleUnbounded 2 field} := by
        rw [show {field | ReversibleUnbounded 2 field} = ⋂ K, reversibleEscapeEvent 2 K by
          ext; simp only [Set.mem_ofPred_eq, Set.mem_iInter, ReversibleUnbounded]
          exact ⟨fun h K => (reversibleEscapeEvent_iff 2 K _).mpr (h (K + 2)),
            fun h K => let ⟨w, hw, hg⟩ := (reversibleEscapeEvent_iff 2 K _).mp (h K); ⟨w, by omega, hg⟩⟩]
        exact MeasurableSet.iInter fun K => measurableSet_reversibleEscapeEvent 2 K
      rw [staticSurvival, infiniteStaticMeasure, Measure.map_apply measurable_currySplitField hm]; rfl)
    effective_static_bulk
    (fun n => by
      have hiff {m : ℕ} (r : Reaction m) : RevSeedReaction (binaryPolymerCRS m 2) r ↔ reactionLeftLength r ≤ 2 ∧ reactionRightLength r ≤ 2 := by
        simp only [RevSeedReaction, binaryPolymerCRS, binaryFood, Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, molLength_reactionLeft, molLength_reactionRight, molLength_reactionProduct]
        have := reaction_length_add r; omega
      rw [← Fintype.card_subtype, ← (by decide : Fintype.card (PolymerSeedReaction 4 2) = 36)]
      exact Fintype.card_le_of_injective
        (fun r : PolymerSeedReaction n 2 => (⟨⟨⟨r.1.1.val, by have h := (hiff r.1).mp r.2; change r.1.2.2.val + 1 ≤ 2 ∧ r.1.1.val - r.1.2.2.val ≤ 2 at h; omega⟩, r.1.2⟩,
          (hiff _).mpr ((hiff r.1).mp r.2)⟩ : PolymerSeedReaction 4 2))
        fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ h => by cases h; rfl)
  have ⟨hQe, hQu, hQp, hQf, hQsrc, hQhist⟩ := model_bundle_of (J := RepositoryChannel) repositoryCRS
    (fun _ r => r.1.1) (fun _ r => r.1.2) (fun _ r => concatMolecule r.1.1 r.1.2 r.2.1)
    (fun _ => splitToQuotient) (fun _ j => (moleculeWord j.1.1 ++ moleculeWord j.1.2, molLength j.1.1))
    canonicalIndex quotientSurvival
    (fun q hq hq1 m => 10 * seedIndex (q / 2) (rationalHalf_pos q hq) (rationalHalf_le_one q hq hq1) m) 34 (fun _ _ => rfl)
    (fun _ _ => by simp [concatMolecule])
    (fun _ _ _ he => by
      have ⟨h1, h2⟩ := List.append_inj (congrArg Prod.fst he) (by rw [moleculeWord_length, moleculeWord_length]; exact congrArg Prod.snd he)
      exact Subtype.ext (Prod.ext (moleculeWord_injective h1) (moleculeWord_injective h2)))
    (fun z => by unfold canonicalIndex; split <;> rfl)
    (fun B z hz => by have h := (mem_splitPrefixCoordinates B z).mp hz; refine (mem_splitPrefixCoordinates B _).mpr ?_; unfold canonicalIndex; split_ifs; exact ⟨h.1, (Nat.sub_le _ _).trans h.1⟩; exact h)
    (fun _ r => by
      set q := splitToOrdered r
      have hcomm : moleculeWord q.1.1 ++ moleculeWord q.1.2 = moleculeWord q.1.2 ++ moleculeWord q.1.1 ↔
          displayedConcat q.1.1 q.1.2 = displayedConcat q.1.2 q.1.1 :=
        ⟨fun h => by simpa [binaryWordCode_append, binaryWordCode_moleculeWord, moleculeWord_length, displayedConcat] using congrArg binaryWordCode h,
         fun h => binaryWordCode_injective_length (by simp [Nat.add_comm])
            (by simpa [binaryWordCode_append, binaryWordCode_moleculeWord, moleculeWord_length, displayedConcat] using h)⟩
      rw [show literalSplitCoordinate r = (moleculeWord q.1.1 ++ moleculeWord q.1.2, molLength q.1.1) from
        Prod.ext (reaction_words_append r).symm (molLength_reactionLeft r).symm]
      unfold splitToQuotient; change _ = (fun j : RepositoryChannel _ => (moleculeWord j.1.1 ++ moleculeWord j.1.2, molLength j.1.1)) (canonical q); unfold canonical
      simp only [canonicalIndex, List.take_left' (moleculeWord_length q.1.1),
        List.drop_left' (moleculeWord_length q.1.1), List.length_append, moleculeWord_length, Nat.add_sub_cancel_left]
      split_ifs with h1 h2 h2
      · exact (h2.elim (fun hn => hn (hcomm.1 h1.2.2.2)) fun hp => by unfold moleculePrecedes at hp; omega).elim
      · exact Prod.ext h1.2.2.2 rfl
      · rfl
      · have hc : displayedConcat q.1.1 q.1.2 = displayedConcat q.1.2 q.1.1 := by_contra fun hn => h2 (Or.inl hn)
        refine (h1 ⟨Nat.succ_pos _, by dsimp [molLength]; omega, ?_, hcomm.2 hc⟩).elim
        have hp : 1 < 2 ^ molLength q.1.1 := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
        by_contra hle; refine h2 (Or.inr ?_)
        unfold moleculePrecedes; by_cases heq : molLength q.1.1 = molLength q.1.2
        · exact Or.inr ⟨heq, by unfold displayedConcat at hc; rw [heq] at hc hp; nlinarith⟩
        · exact Or.inl (by omega))
    (fun _ _ q => by
      have he : fieldOR splitToQuotient (fun r => q (splitToQuotient r)) = q := funext fun j => propext
        ⟨fun ⟨_, h, hq⟩ => h ▸ hq, fun hq => by
          obtain ⟨r, _, hl, hr, _⟩ := source_append_split (field := fun _ _ => True)
            (List.length_pos_iff.mpr (moleculeWord_nonempty j.1.1)) (List.length_pos_iff.mpr (moleculeWord_nonempty j.1.2))
            (by simpa [moleculeWord_length] using j.2.1) trivial
          have ho : splitToOrdered r = ⟨j.1, j.2.1⟩ := Subtype.ext (Prod.ext (moleculeWord_injective hl) (moleculeWord_injective hr))
          have hq' : splitToQuotient r = j := by simp [splitToQuotient, ho, canonical, dite_eq_left j.2.2]
          exact ⟨r, hq', by dsimp; rwa [hq']⟩⟩
      conv_lhs => rw [← he]
      exact quotientClosure_OR _)
    (fun _ => rfl)
    (fun q hq hq1 m hm a ha n hn => by
      have hh := rationalHalf_pos q hq; have hh1 := rationalHalf_le_one q hq hq1
      let a0 := rationalParameter q hq.le hq1
      let h0 : I := ⟨(a0 : ℝ) / 2, div_nonneg a0.2.1 (by norm_num), by linarith [a0.2.2]⟩
      let π := @splitToQuotient n
      let fp j := fixedPoolParameter h0 (Finset.univ.filter fun r => π r = j).card
      let E ω := m * (quotientClosure n (10 * seedIndex (q / 2) hh hh1 m) (Finset.univ.filter ω)).card < (m - 1) * Fintype.card (Molecule n)
      have hfib (j : RepositoryChannel n) : (Finset.univ.filter fun r : Reaction n => π r = j).card ≤ 2 :=
        (Finset.card_le_card_of_injOn (t := ({⟨j.1, j.2.1⟩, ⟨j.1.swap, by have := j.2.1; dsimp; omega⟩} : Finset (OrderedChannel n)))
          splitToOrdered (fun r hr => by
            have hv : (π r).1 = (splitToOrdered r).1 ∨ (π r).1 = (splitToOrdered r).1.swap := by
              unfold π splitToQuotient canonical; split <;> [exact Or.inl rfl; exact Or.inr rfl]
            rw [(Finset.mem_filter.mp hr).2] at hv; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
            exact hv.imp (fun h => Subtype.ext h.symm) fun h => Subtype.ext (by simpa using (congrArg Prod.swap h).symm))
          fun r _ s _ he => literalSplitCoordinate_injective n <| Prod.ext
            (by have ⟨h1, h2⟩ : reactionLeft r = reactionLeft s ∧ reactionRight r = reactionRight s :=
                  by simpa [splitToOrdered, Subtype.ext_iff, Prod.ext_iff] using he
                change moleculeWord (reactionProduct r) = moleculeWord (reactionProduct s)
                rw [← reaction_words_append r, ← reaction_words_append s, h1, h2])
            (by simpa [literalSplitCoordinate, splitToOrdered] using congrArg (fun q : OrderedChannel n => molLength q.1.1) he)).trans
          ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))
      have hmap : (colLaw (Reaction n) h0).map (fieldOR π) = Measure.pi fun j => ambientCoordLaw (fp j) := by
        let e : (Reaction n → Prop) ≃ (∀ j : RepositoryChannel n, {r : Reaction n // π r = j} → Prop) :=
          ⟨fun ω _ r => ω r.1, fun f r => f (π r) ⟨r, rfl⟩, fun _ => rfl,
           fun _ => funext fun _ => funext fun ⟨_, hr⟩ => by subst hr; rfl⟩
        have he_map : (colLaw (Reaction n) h0).map e = Measure.pi fun j => colLaw {r : Reaction n // π r = j} h0 := by
          refine Measure.ext_of_singleton fun f => ?_
          rw [map_apply_fin, show e ⁻¹' {f} = {e.symm f} by ext; simp [← e.eq_symm_apply]]
          simp only [colLaw, Measure.pi_singleton]
          rw [← (Equiv.sigmaFiberEquiv π).prod_comp, Fintype.prod_sigma]
          exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun ⟨_, hr⟩ _ => by subst hr; rfl
        have hcomp : fieldOR π = (fun f j => ∃ r ∈ (Finset.univ : Finset {r : Reaction n // π r = j}), f j r) ∘ e :=
          funext fun _ => funext fun _ => propext ⟨fun ⟨r, hr, hω⟩ => ⟨⟨r, hr⟩, Finset.mem_univ _, hω⟩, fun ⟨⟨r, hr⟩, _, hω⟩ => ⟨r, hr, hω⟩⟩
        rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), he_map,
          Measure.pi_map_pi (f := fun j (v : {r : Reaction n // π r = j} → Prop) => ∃ r ∈ (Finset.univ : Finset _), v r)
            fun _ => (measurable_of_finite _).aemeasurable]
        congr 1; funext j; rw [colLaw_pool_map, Finset.card_univ, Fintype.card_subtype]
      have hi := product_decreasing_mono fp (fun _ => a)
        (fun j => (Subtype.mk_le_mk.mpr <|
          calc (1 : ℝ) - (1 - (a0 : ℝ) / 2) ^ _ ≤ 1 - (1 - (a0 : ℝ) / 2) ^ 2 :=
                sub_le_sub_left (pow_le_pow_of_le_one (by linarith [a0.2.2]) (by linarith [a0.2.1]) (by convert hfib j)) 1
            _ ≤ (a0 : ℝ) := by nlinarith [sq_nonneg (a0 : ℝ)] : fp j ≤ a0).trans ha)
        E (fun _ _ hxy hy => lt_of_le_of_lt (Nat.mul_le_mul_left m (Finset.card_le_card (revClosure_mono _
          fun _ hj => mem_uf (hxy _ (Finset.mem_filter.mp hj).2)))) hy)
      rw [← hmap, map_apply_fin] at hi
      refine hi.trans (le_of_eq_of_le ?_ (effective_static_bulk (q / 2) hh hh1 m hm h0 (le_of_eq (Subtype.ext (by simp [rationalParameter, h0, a0]))) n hn))
      congr 1; ext ω; simp [E, π, quotientClosure_OR, staticOpenReactions])
    (fun n => by
      let G := {uv : Molecule 2 × Molecule 2 // displayedConcat uv.1 uv.2 ≠ displayedConcat uv.2 uv.1 ∨ moleculePrecedes uv.1 uv.2}
      rw [← show Fintype.card G = 34 by decide, ← Fintype.card_subtype]
      have hfac (r : RepositoryChannel n) (hs : RevSeedReaction (repositoryCRS n 2) r) : molLength r.1.1 ≤ 2 ∧ molLength r.1.2 ≤ 2 := by
        simp only [RevSeedReaction, repositoryCRS, binaryFood, Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, concatMolecule, molLength_moleculeOfCode] at hs
        omega
      let low (x : Molecule n) (h : molLength x ≤ 2) : Molecule 2 := ⟨⟨x.1.val, by unfold molLength at h; omega⟩, x.2⟩
      have hlow {x y : Molecule n} (hx : molLength x ≤ 2) (hy : molLength y ≤ 2) (h : low x hx = low y hy) : x = y := by
        rcases x with ⟨⟨_, _⟩, _⟩; rcases y with ⟨⟨_, _⟩, _⟩; cases h; rfl
      exact Fintype.card_le_of_injective
        (fun r : {r : RepositoryChannel n // RevSeedReaction (repositoryCRS n 2) r} => (⟨(low r.1.1.1 (hfac r.1 r.2).1, low r.1.1.2 (hfac r.1 r.2).2), r.1.2.2⟩ : G))
        fun r s h => Subtype.ext <| Subtype.ext <| Prod.ext
          (hlow (hfac _ r.2).1 (hfac _ s.2).1 (congrArg (·.1.1) h))
          (hlow (hfac _ r.2).2 (hfac _ s.2).2 (congrArg (·.1.2) h)))
  refine ⟨⟨hSe, hSu, hSp, hSf⟩, ⟨hQe, hQu, hQp, hQf⟩, ⟨fun n m K hn hm p hp hp1 q hq hq1 hk hpool s hs hs1 ε hε => ?_, hQsrc⟩,
    hShist, hQhist, fun a ha => ?_⟩
  · let a := rationalParameter p hp hp1; let lam : ℝ := (a : ℝ) * Fintype.card (Reaction n) / n
    have he : catalysisP n lam = a := Subtype.ext <| by
      have : 0 < Fintype.card (Reaction n) := Fintype.card_pos_iff.mpr ⟨⟨⟨1, by omega⟩, ⟨0, by positivity⟩, ⟨0, by simp⟩⟩⟩
      have hr : rawCatalysisP n lam = a := by unfold rawCatalysisP lam; field_simp
      change min 1 (max 0 (rawCatalysisP n lam)) = (a : ℝ); rw [hr, max_eq_right a.2.1, min_eq_right a.2.2]
    have hcat : splitCatalyticProbability n a = law (X := Molecule n) (fun _ : Reaction n => a)
        {ω | ∃ S : Finset (Reaction n), IsRevRAF (binaryPolymerCRS n 2) (fun x r => ω r x) S} := by
      let e : (Reaction n → Molecule n → Prop) ≃ CatalysisSample n :=
        ⟨fun ω => ({z | ω z.2.1 z.1}, {z | ω z.2.1 z.1}), fun s r x => catalysisOf s x r,
         fun ω => funext fun r => funext fun x => propext (by by_cases h : RevSeedReaction (binaryPolymerCRS n 2) r <;> simp [catalysisOf, h]),
         fun ⟨A, B⟩ => Prod.ext (by ext ⟨x, r, hr⟩; simp [catalysisOf, hr]) (by ext ⟨x, r, hr⟩; simp [catalysisOf, hr])⟩
      have hmap : (law (X := Molecule n) (fun _ : Reaction n => a)).map e = uniformCatalysisMeasure n lam := by
        refine Measure.ext_of_singleton fun ⟨A, B⟩ => ?_
        have hsb {α : Type} [Fintype α] (S : Set α) : setBernoulli (Set.univ : Set α) a {S} = ∏ z : α, ambientCoordLaw a {z ∈ S} := by
          rw [setBernoulli_eq_map, map_apply_fin,
            show (fun v : α → Prop => {z | v z}) ⁻¹' {S} = {fun z => z ∈ S} by ext v; simp [Set.ext_iff, funext_iff],
            Measure.infinitePi_eq_pi, Measure.pi_singleton]
          simp [ambientCoordLaw, bernoulliMeasure_def]
        rw [map_apply_fin, show e ⁻¹' {(A, B)} = {e.symm (A, B)} by ext; simp [← e.eq_symm_apply],
          uniformCatalysisMeasure, he, ← Set.singleton_prod_singleton, Measure.prod_prod, hsb A, hsb B]
        simp only [law, colLaw, Measure.pi_singleton]
        rw [← (Equiv.sumCompl (RevSeedReaction (binaryPolymerCRS n 2))).prod_comp, Fintype.prod_sum_type,
          Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
        congr 1 <;> exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun x _ => by simp [e, catalysisOf, r.2]
      rw [splitCatalyticProbability, ← hmap, map_apply_fin]; congr 1; ext ω
      have hc : catalysisOf (e ω) = (fun x r => ω r x) := funext fun x => funext fun r => congrFun (congrFun (e.left_inv ω) r) x
      simp only [Set.mem_preimage, HasRAFEvent, Set.mem_ofPred_eq, hc]
    rw [hcat]; exact hSsrc n m K (by omega) hm p hp hp1 q hq hq1 hk hpool s hs hs1 ε hε
  · have hc : (Fintype.card (Reaction (sparseWitnessCap 2))).choose 2 = 712483666919430 := by
      rw [show sparseWitnessCap 2 = 20 from rfl, show Fintype.card (Reaction 20) = 37748740 by simp [Reaction, Word]; decide]
      norm_num [Nat.choose_two_right]
    exact (hc ▸ hSp a 2).trans_lt ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.2.1 ha 2) (by norm_num)).trans_lt (by norm_num))

end RAFCriticalWindowQuantitative
