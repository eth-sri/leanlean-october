import proofs.Model

open Finset MeasureTheory ProbabilityTheory unitInterval HordijkSteelThreshold RAF.Concrete RAF.Polymer
  RAFCriticalWindowQuantitative RAFEmergenceApprox.Generic RAFReactionQuotient OverlapCorrectedRAF.Source

lemma canonical_cases (o : OrderedChannel n) : ((canonical o).1 = o.1 ∨ (canonical o).1 = o.1.swap) ∧ canonicalIndex (mark o.1) = mark (canonical o).1 := by
  have (u v : Molecule n) : displayedConcat u v = code (word u ++ word v) := by
    grind [displayedConcat, code_append, word_code]
  unfold canonical canonicalIndex
  split <;> grind [@code_inj (word o.1.2 ++ word o.1.1)]

noncomputable def quotientModel : Model canonicalIndex RepositoryChannel (fun n => repositoryCRS n 2) (fun _ => splitToQuotient)
    (fun q hq hq1 => seedIndex (q / 2) (rationalHalf_pos q hq) (rationalHalf_le_one q hq hq1)) where
  ok z := by unfold canonicalIndex; split_ifs <;> simp
  ι n j := mark j.1
  inj n j j' h := by grind [List.append_inj]
  surj n j := by
    obtain ⟨r, h1, h2⟩ := exists_reaction n (word_ne j.1.1) (word_ne j.1.2) (by simpa using j.2.1)
    exact ⟨r, by grind [splitToQuotient, splitToOrdered, canonical]⟩
  food _ := rfl
  lhs n r := by
    rcases (canonical_cases (splitToOrdered r)).1 with h | h <;> simp_all [repositoryCRS, splitToQuotient, splitToOrdered, pair_comm]
  rhs n r := by
    have := congrArg Prod.fst (canonical_cases (splitToOrdered r)).2
    refine singleton_inj.2 (word_inj ?_)
    rw [word_concat, word_product]
    grind [splitToQuotient, splitToOrdered, canonicalIndex]
  read n r := (canonical_cases (splitToOrdered r)).2.symm
  bad q hq hq1 a h := bad _ _ fun K => by
    have h1 := card_le_mul_card_image (f := canonicalIndex) K 2 fun z _ => (card_le_card (t := {z, (z.1, z.1.length - z.2)}) fun y hy => by grind [canonicalIndex]).trans card_le_two
    have h2 := marks a (K.image canonicalIndex) {False}
    have h3 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
    simp only [forall_mem_image, law_false, Set.mem_singleton_iff, eq_iff_iff, iff_false] at h2
    refine h2.trans_le ((pow_le_pow_left' ?_ _).trans ((pow_mul _ _ _).symm.trans_le (pow_le_pow_right_of_le_one' (by simp; positivity) h1)))
    push_cast
    rw [← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (q : ℝ)])

theorem RAFCriticalWindowQuantitative.quantitative_critical_window_resolution :
    ProfileGuarantees staticSurvival splitEscapeProbability splitTotalInterval splitEvaluationCap
      splitSparseCoefficient ∧
    ProfileGuarantees quotientSurvival quotientEscapeProbability quotientTotalInterval quotientEvaluationCap
      quotientSparseCoefficient ∧
    SourceGuarantees ∧
    (∀ N k S x, x ∈ temporaryReactionClosure (n := N) 2 S → 2 ^ (k + 1) < molLength x →
      ∃ T, ProductiveHistory (binaryPolymerCRS N 2) S k T ∧ T.card = k ∧ T ⊆ S) ∧
    (∀ N k S x, x ∈ quotientClosure N 2 S → 2 ^ (k + 1) < molLength x →
      ∃ T, ProductiveHistory (repositoryCRS N 2) S k T ∧ T.card = k ∧ T ⊆ S) ∧
    ∀ a : I, (a : ℝ) ≤ 1 / 10 ^ 20 → (staticSurvival a).toReal < 8 / 10 ^ 26 := by
  have h0 : staticSurvival = fun a => infiniteSplitPi a (unb id) := funext fun _ => (MeasurableEquiv.curry _ _ _).map_apply _
  have h1 := splitModel.profile
  have h2 := quotientModel.profile
  rw [← h0] at h1
  refine ⟨h1, h2, ⟨fun n m K hn => ?_, fun n m K _ => quotientModel.source h2 (by decide) n m K⟩, fun N k S x hx => splitModel.hist ((mem_full _).2 (by simpa [temporaryReactionClosure] using hx)) k,
    fun N k S x hx => quotientModel.hist ((mem_full _).2 (by simpa [quotientClosure] using hx)) k, fun a ha => ?_⟩
  · simp only [split_source hn]
    exact splitModel.source h1 (by decide) n m K
  · have := h1.power_bound a 2
    beta_reduce at this
    rw [show Fintype.card (Reaction (sparseWitnessCap 2)) = 37748740 by
      change Fintype.card (Reaction 20) = _
      simp [Fin.sum_univ_succ], Nat.choose_two_right] at this
    have := pow_le_pow_left₀ a.2.1 ha 2
    push_cast at *
    linarith