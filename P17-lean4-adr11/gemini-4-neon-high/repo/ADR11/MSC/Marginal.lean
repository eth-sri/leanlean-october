module

public import ADR11.Trees.Hierarchy

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {L : Type*} [Fintype L] [DecidableEq L] {L' : Type*} [Fintype L'] [DecidableEq L']

private abbrev Fs (α : Type*) := Finset (Finset α)
private abbrev tr (e : L' ↪ L) (A : Finset L) : Finset L' := univ.filter fun l => e l ∈ A
private abbrev sub (S A : Finset X) : Finset S := A.subtype (· ∈ S)

private def restrictForest (e : L' ↪ L) (F : Fs L) : Fs L' :=
  (F.filter fun A => ∃ l, e l ∈ A).image (tr e)

omit [Fintype L] in
private theorem mem_rF (e : L' ↪ L) {F : Fs L} {D : Finset L'} :
    D ∈ restrictForest e F ↔ ∃ A ∈ F, (∃ l, e l ∈ A) ∧ tr e A = D := by
  simp only [restrictForest, mem_image, mem_filter, and_assoc]

omit [Fintype L] [DecidableEq L'] in
private theorem tr_mono (e : L' ↪ L) {A B : Finset L} (h : A ⊆ B) : tr e A ⊆ tr e B :=
  fun _ hl => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hl).2⟩

omit [Fintype L] in
private theorem isForest_rF {F : Fs L} (hF : IsForest F) (e : L' ↪ L) : IsForest (restrictForest e F) := by
  refine ⟨fun D hD => let ⟨_, _, ⟨l, hl⟩, eD⟩ := (mem_rF e).1 hD; ⟨l, eD ▸ mem_filter.2 ⟨mem_univ l, hl⟩⟩,
    fun D hD D' hD' => ?_⟩
  obtain ⟨A, hA, -, rfl⟩ := (mem_rF e).1 hD; obtain ⟨B, hB, -, rfl⟩ := (mem_rF e).1 hD'
  rcases hF.2 A hA B hB with h | h | h
  · exact .inl (tr_mono e h)
  · exact .inr (.inl (tr_mono e h))
  · exact .inr (.inr (disjoint_left.2 fun _ h1 h2 => disjoint_left.1 h (mem_filter.1 h1).2 (mem_filter.1 h2).2))

omit [DecidableEq L'] in
private theorem tr_inj {F : Fs L} (hF : IsForest F) (e : L' ↪ L)
    {A B : Finset L} (hA : A ∈ roots F) (hB : B ∈ roots F) (hm : ∃ l, e l ∈ A) (h : tr e A = tr e B) : A = B :=
  let ⟨l, hl⟩ := hm
  hF.eq_of_mem_roots_of_mem hA hB hl (mem_filter.1 (show l ∈ tr e B from h ▸ mem_filter.2 ⟨mem_univ l, hl⟩)).2

private theorem mem_roots_rF {F : Fs L} (hF : IsForest F) (e : L' ↪ L) {D : Finset L'} :
    D ∈ roots (restrictForest e F) ↔ ∃ A ∈ roots F, (∃ l, e l ∈ A) ∧ tr e A = D := by
  refine ⟨fun hD => ?_, fun ⟨A, hA, ⟨l, hl⟩, hEq⟩ => ?_⟩
  · obtain ⟨hDF, hmax⟩ := mem_roots.1 hD; obtain ⟨A, hA, ⟨l, hl⟩, rfl⟩ := (mem_rF e).1 hDF
    obtain ⟨R, hR, hAR⟩ := exists_mem_roots_subset hA
    exact ⟨R, hR, ⟨l, hAR hl⟩, hmax _ ((mem_rF e).2 ⟨R, roots_subset F hR, ⟨l, hAR hl⟩, rfl⟩) (tr_mono e hAR)⟩
  · subst hEq
    refine mem_roots.2 ⟨(mem_rF e).2 ⟨A, roots_subset F hA, ⟨l, hl⟩, rfl⟩, fun D hD hAD => ?_⟩
    obtain ⟨B, hB, -, rfl⟩ := (mem_rF e).1 hD; obtain ⟨R, hR, hBR⟩ := exists_mem_roots_subset hB
    have hAR := hF.eq_of_mem_roots_of_mem hA hR hl (hBR (mem_filter.1 (hAD (mem_filter.2 ⟨mem_univ l, hl⟩))).2)
    subst hAR; exact subset_antisymm (tr_mono e hBR) hAD

private theorem rF_merge {F : Fs L} (e : L' ↪ L) {A B : Finset L} (hA : A ∈ roots F) (hB : B ∈ roots F) :
    restrictForest e (insert (A ∪ B) F) =
      if (∃ l, e l ∈ A) ∧ (∃ l, e l ∈ B) then insert (tr e A ∪ tr e B) (restrictForest e F)
      else restrictForest e F := by
  have hun : tr e (A ∪ B) = tr e A ∪ tr e B := by ext l; simp [tr]
  have hemp {C : Finset L} (h : ¬ ∃ l, e l ∈ C) : tr e C = ∅ := by ext l; simp [tr]; exact fun hl => h ⟨l, hl⟩
  have hins : restrictForest e (insert (A ∪ B) F) =
      if (∃ l, e l ∈ A) ∨ (∃ l, e l ∈ B) then insert (tr e A ∪ tr e B) (restrictForest e F) else restrictForest e F := by
    unfold restrictForest; rw [filter_insert]; simp only [mem_union, exists_or]; split_ifs <;> simp [hun]
  rw [hins]; by_cases hAm : ∃ l, e l ∈ A <;> by_cases hBm : ∃ l, e l ∈ B
  · simp [hAm, hBm]
  · simp [hAm, hBm, hemp hBm, insert_eq_of_mem ((mem_rF e).2 ⟨A, roots_subset F hA, hAm, rfl⟩)]
  · simp [hAm, hBm, hemp hAm, insert_eq_of_mem ((mem_rF e).2 ⟨B, roots_subset F hB, hBm, rfl⟩)]
  · simp [hAm, hBm]

private theorem sum_kingmanGenerator_rF {F : Fs L} (hF : IsForest F) (e : L' ↪ L) (w : Fs L' → ℝ) :
    ∑ G, kingmanGenerator F G * w (restrictForest e G) =
      ∑ G', kingmanGenerator (restrictForest e F) G' * w G' := by
  rw [hF.sum_kingmanGenerator_mul, (isForest_rF hF e).sum_kingmanGenerator_mul]
  set rF := restrictForest e F
  set M₂ := (merges F).filter fun H => restrictForest e H ≠ rF
  have htrR {C} (hC : C ∈ roots F) (hm : ∃ l, e l ∈ C) : tr e C ∈ roots rF := (mem_roots_rF hF e).2 ⟨C, hC, hm, rfl⟩
  have hne_iff {H : Fs L} : (H ∈ merges F ∧ restrictForest e H ≠ rF) ↔
      ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ (∃ l, e l ∈ A) ∧ (∃ l, e l ∈ B) ∧ H = insert (A ∪ B) F := by
    refine ⟨fun ⟨hH, hne⟩ => ?_, fun ⟨A, hA, B, hB, hAB, hAm, hBm, hEq⟩ => ?_⟩
    · obtain ⟨A, hA, B, hB, hAB, rfl⟩ := mem_merges.1 hH; rw [rF_merge e hA hB] at hne
      by_cases h : (∃ l, e l ∈ A) ∧ (∃ l, e l ∈ B)
      · exact ⟨A, hA, B, hB, hAB, h.1, h.2, rfl⟩
      · simp [h, rF] at hne
    · subst hEq; refine ⟨mem_merges.2 ⟨A, hA, B, hB, hAB, rfl⟩, fun h => ?_⟩
      rw [rF_merge e hA hB, ite_eq_left ⟨hAm, hBm⟩] at h
      exact union_not_mem_of_mem_roots (htrR hA hAm) (htrR hB hBm) (fun h' => hAB (tr_inj hF e hA hB hAm h')) (h ▸ mem_insert_self _ _)
  have himage : M₂.image (restrictForest e) = merges rF := by
    ext H'; rw [mem_image]; refine ⟨?_, fun hH' => ?_⟩
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨A, hA, B, hB, hAB, hAm, hBm, rfl⟩ := hne_iff.1 (mem_filter.1 hH)
      rw [rF_merge e hA hB, ite_eq_left ⟨hAm, hBm⟩]
      exact mem_merges.2 ⟨_, htrR hA hAm, _, htrR hB hBm, fun h' => hAB (tr_inj hF e hA hB hAm h'), rfl⟩
    · obtain ⟨A', hA', B', hB', hAB', rfl⟩ := mem_merges.1 hH'
      obtain ⟨A, hA, hAm, rfl⟩ := (mem_roots_rF hF e).1 hA'; obtain ⟨B, hB, hBm, rfl⟩ := (mem_roots_rF hF e).1 hB'
      exact ⟨insert (A ∪ B) F, mem_filter.2 (hne_iff.2 ⟨A, hA, B, hB, fun h => hAB' (h ▸ rfl), hAm, hBm, rfl⟩),
        by rw [rF_merge e hA hB, ite_eq_left ⟨hAm, hBm⟩]⟩
  have hinj : Set.InjOn (restrictForest e) (M₂ : Set (Fs L)) := fun H₁ hH₁ H₂ hH₂ h12 => by
    obtain ⟨A₁, hA₁, B₁, hB₁, hAB₁, hA₁m, hB₁m, rfl⟩ := hne_iff.1 (mem_filter.1 (mem_coe.1 hH₁))
    obtain ⟨A₂, hA₂, B₂, hB₂, -, hA₂m, hB₂m, rfl⟩ := hne_iff.1 (mem_filter.1 (mem_coe.1 hH₂))
    rw [rF_merge e hA₁ hB₁, ite_eq_left ⟨hA₁m, hB₁m⟩, rF_merge e hA₂ hB₂, ite_eq_left ⟨hA₂m, hB₂m⟩] at h12
    have hU : tr e A₁ ∪ tr e B₁ = tr e A₂ ∪ tr e B₂ :=
      (mem_insert.1 (h12 ▸ mem_insert_self _ rF)).resolve_right
        (union_not_mem_of_mem_roots (htrR hA₁ hA₁m) (htrR hB₁ hB₁m) (fun h' => hAB₁ (tr_inj hF e hA₁ hB₁ hA₁m h')))
    have hin {C} (hC : C ∈ roots F) : (∃ l, e l ∈ C) → tr e C ⊆ tr e A₂ ∪ tr e B₂ → C = A₂ ∨ C = B₂ :=
      fun ⟨l, hl⟩ hsub => (mem_union.1 (hsub (mem_filter.2 ⟨mem_univ l, hl⟩))).imp
        (fun h => hF.eq_of_mem_roots_of_mem hC hA₂ hl (by simpa [tr] using h))
        (fun h => hF.eq_of_mem_roots_of_mem hC hB₂ hl (by simpa [tr] using h))
    rcases hin hA₁ hA₁m (hU ▸ subset_union_left) with rfl | rfl <;>
      rcases hin hB₁ hB₁m (hU ▸ subset_union_right) with rfl | rfl <;>
      first | exact absurd rfl hAB₁ | rfl | rw [union_comm]
  have hcard : #((merges F).filter fun H => restrictForest e H = rF) + #(merges rF) = #(merges F) := by
    rw [← himage, card_image_of_injOn hinj, card_filter_add_card_filter_not]
  rw [hF.card_merges, (isForest_rF hF e).card_merges] at hcard
  have hcardR : ((#((merges F).filter fun H => restrictForest e H = rF) : ℕ) : ℝ) + ((#(roots rF)).choose 2 : ℝ) =
      ((#(roots F)).choose 2 : ℝ) := by exact_mod_cast hcard
  rw [← sum_filter_add_sum_filter_not (merges F) (fun H => restrictForest e H = rF),
    sum_congr rfl fun H hH => by rw [(mem_filter.1 hH).2], sum_const, nsmul_eq_mul, ← himage, sum_image hinj]
  change _ = -((#(roots rF)).choose 2 : ℝ) * w rF + ∑ x ∈ merges F with ¬ restrictForest e x = rF, w (restrictForest e x)
  linear_combination hcardR * w rF

private theorem kingmanTransition_lump {F : Fs L} (hF : IsForest F) (e : L' ↪ L) (t : ℝ) (G' : Fs L') :
    ∑ G, (if restrictForest e G = G' then kingmanTransition t F G else 0) =
      kingmanTransition t (restrictForest e F) G' := by
  have hpow : ∀ n {F : Fs L}, IsForest F → ∀ w : Fs L' → ℝ,
      ∑ G, (kingmanGenerator ^ n) F G * w (restrictForest e G) =
        ∑ G', (kingmanGenerator ^ n) (restrictForest e F) G' * w G' := by
    intro n; induction n with
    | zero => intro F _ w; simp [Matrix.one_apply]
    | succ n ih =>
      intro F hF w
      simp_rw [pow_succ', Matrix.mul_apply, sum_mul]; rw [sum_comm]; simp_rw [mul_assoc, ← mul_sum]
      rw [hF.sum_kingmanGenerator_mul, ih hF, sum_congr rfl fun H hH => ih (hF.of_mem_merges hH).1 w,
        ← hF.sum_kingmanGenerator_mul fun H => ∑ G', (kingmanGenerator ^ n) (restrictForest e H) G' * w G',
        sum_kingmanGenerator_rF hF e fun H' => ∑ G', (kingmanGenerator ^ n) H' G' * w G']
      simp_rw [mul_sum]; rw [sum_comm]
  let w : Fs L' → ℝ := fun G'' => if G'' = G' then 1 else 0
  have heq := (hasSum_sum fun G _ => (hasSum_exp_apply (t • kingmanGenerator (L := L)) F G).mul_right (w (restrictForest e G))).unique
    ((hasSum_sum fun G' _ => (hasSum_exp_apply (t • kingmanGenerator (L := L')) (restrictForest e F) G').mul_right (w G')).congr_fun fun n => by
      simp_rw [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; rw [hpow n hF w])
  simpa only [kingmanTransition, w, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using heq

private theorem kingmanAbsorption_lump {F : Fs L} (hF : IsForest F) (e : L' ↪ L) (G' : Fs L') :
    ∑ G, (if restrictForest e G = G' then kingmanAbsorption F G else 0) =
      kingmanAbsorption (restrictForest e F) G' := by
  have h1 : Filter.Tendsto (fun t => ∑ G, if restrictForest e G = G' then kingmanTransition t F G else 0)
      Filter.atTop (nhds (∑ G, if restrictForest e G = G' then kingmanAbsorption F G else 0)) :=
    tendsto_finsetSum _ fun G _ => by split_ifs; exacts [tendsto_kingmanTransition hF G, tendsto_const_nhds]
  simp_rw [kingmanTransition_lump hF e] at h1
  exact tendsto_nhds_unique h1 (tendsto_kingmanTransition (isForest_rF hF e) G')

private theorem sum_ite_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) (p : α → ℝ) (c : γ) :
    ∑ b, (if g b = c then ∑ a, (if f a = b then p a else 0) else 0) =
      ∑ a, if g (f a) = c then p a else 0 := by
  simp_rw [show ∀ b, (if g b = c then ∑ a, (if f a = b then p a else 0) else 0) =
    ∑ a, if f a = b then (if g b = c then p a else 0) else 0 from fun b => by split_ifs <;> simp]
  rw [sum_comm]; simp

omit [Fintype X] in
private theorem rF_sampledForest (e : L' ↪ L) (s : L → X) (A : Finset X) :
    restrictForest e (sampledForest s A) = sampledForest (s ∘ e) A := by
  ext D; rw [mem_rF, mem_sampledForest]; constructor
  · rintro ⟨_, hC, ⟨l', hl'⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := mem_sampledForest.1 hC; rw [mem_singleton] at hl'; subst hl'
    exact ⟨l', hl, by ext m; simp [tr, e.injective.eq_iff, eq_comm]⟩
  · rintro ⟨l', hl', rfl⟩
    exact ⟨{e l'}, mem_sampledForest.2 ⟨e l', hl', rfl⟩, ⟨l', mem_singleton_self _⟩, by ext m; simp [tr, e.injective.eq_iff]⟩

private theorem forestDist_comp_embedding {H : Fs X} (hH : IsHierarchy H)
    (len : Finset X → ℝ) (s : L → X) (e : L' ↪ L) {A : Finset X} (hA : A ∈ H) (G' : Fs L') :
    forestDist H len (s ∘ e) A G' = ∑ G, if restrictForest e G = G' then forestDist H len s A G else 0 := by
  induction A using Finset.strongInduction generalizing G' with
  | H A ih =>
  have hrunion F₁ F₂ : restrictForest e (F₁ ∪ F₂) = restrictForest e F₁ ∪ restrictForest e F₂ := by
    unfold restrictForest; rw [filter_union, image_union]
  have hent F' : enteringDist H len (s ∘ e) A F' =
      ∑ F, if restrictForest e F = F' then enteringDist H len s A F else 0 := by
    unfold enteringDist
    rw [sum_ite_comp (fun f : childClusters H A → Fs L => univ.sup f ∪ sampledForest s A) (restrictForest e)]
    have hP (f' : childClusters H A → Fs L') :
        ∏ B : childClusters H A, forestDist H len (s ∘ e) B (f' B) =
          ∑ f : childClusters H A → Fs L,
            if (fun B => restrictForest e (f B)) = f' then ∏ B : childClusters H A, forestDist H len s B (f B) else 0 := by
      simp_rw [fun B : childClusters H A => ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1 (f' B)]
      rw [Fintype.prod_sum]; exact sum_congr rfl fun f _ => by rw [prod_ite_zero]; simp [funext_iff]
    simp_rw [hP]
    rw [sum_ite_comp (fun f : childClusters H A → Fs L => fun B => restrictForest e (f B))
      (fun f' => univ.sup f' ∪ sampledForest (s ∘ e) A)]
    exact sum_congr rfl fun f _ => by
      rw [hrunion, apply_sup_eq_sup_comp (restrictForest e) hrunion (by simp [restrictForest]), rF_sampledForest]; rfl
  rw [forestDist_eq_sum_entering]; simp_rw [hent, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]; simp only [sum_ite_eq, mem_univ, ite_true]
  rw [sum_congr rfl fun F _ => show enteringDist H len s A F * populationKernel len A (restrictForest e F) G' =
      enteringDist H len s A F * ∑ G, (if restrictForest e G = G' then populationKernel len A F G else 0) by
    by_cases h0 : enteringDist H len s A F = 0; · simp [h0]
    · unfold populationKernel; split_ifs
      · rw [kingmanAbsorption_lump (enteringDist_support hH len s h0).1]
      · rw [kingmanTransition_lump (enteringDist_support hH len s h0).1]]
  simp_rw [mul_sum, mul_ite, mul_zero]; rw [sum_comm]
  exact sum_congr rfl fun G _ => by rw [forestDist_eq_sum_entering]; split_ifs <;> simp

private theorem sum_pi_reindex {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {T : Finset ι} {T' : Finset ι'} (P : ι → Prop) [DecidablePred P] (τ : ι → ι')
    (hmaps : ∀ i ∈ T, P i → τ i ∈ T') (hinj : ∀ i ∈ T, ∀ j ∈ T, P i → P j → τ i = τ j → i = j)
    (hsurj : ∀ i' ∈ T', ∃ i ∈ T, P i ∧ τ i = i')
    (φ : ι → Fs L → ℝ) (ψ : ι' → Fs L → ℝ)
    (h0 : ∀ i ∈ T, ¬ P i → ∀ F, φ i F = if F = ∅ then 1 else 0)
    (h1 : ∀ i ∈ T, P i → φ i = ψ (τ i)) (c F : Fs L) :
    (∑ f : T → Fs L, if univ.sup f ∪ c = F then ∏ i : T, φ i (f i) else 0) =
      ∑ g : T' → Fs L, if univ.sup g ∪ c = F then ∏ i : T', ψ i (g i) else 0 := by
  let e : {i : T // P i} ≃ T' := Equiv.ofBijective (fun i => ⟨τ i.1, hmaps i.1 i.1.2 i.2⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (hinj a.1 a.1.2 b.1 b.1.2 a.2 b.2 (congrArg Subtype.val h))),
     fun i' => let ⟨i, hiT, hiP, hτ⟩ := hsurj i'.1 i'.2; ⟨⟨⟨i, hiT⟩, hiP⟩, Subtype.ext hτ⟩⟩
  rw [(sum_subset (filter_subset (fun f : T → Fs L => ∀ i : T, ¬ P i → f i = ∅) univ) fun f _ hf => by
    simp only [mem_filter, mem_univ, true_and, not_forall] at hf; obtain ⟨i, hPi, hfi⟩ := hf
    rw [prod_eq_zero (mem_univ i) (by rw [h0 i i.2 hPi, ite_eq_right hfi]), ite_self]).symm]
  refine sum_nbij' (fun f i' => f (e.symm i').1) (fun g i => if h : P i then g (e ⟨i, h⟩) else ∅)
    (fun _ _ => mem_univ _) (fun g _ => mem_filter.2 ⟨mem_univ _, fun i hi => dite_eq_right hi⟩)
    (fun f hf => funext fun i => by by_cases hi : P i <;> simp [hi, (mem_filter.1 hf).2])
    (fun g _ => funext fun i' => by simp [(e.symm i').2]) (fun f hf => ?_)
  have hfp := (mem_filter.1 hf).2
  have hsup : univ.sup f = univ.sup fun i' : T' => f (e.symm i').1 :=
    le_antisymm (Finset.sup_le fun i _ => if hi : P i then by
      simpa using le_sup (f := fun i' : T' => f (e.symm i').1) (mem_univ (e ⟨i, hi⟩))
      else (hfp i hi).symm ▸ bot_le) (Finset.sup_le fun _ _ => le_sup (f := f) (mem_univ _))
  have hprod : ∏ i : T, φ i (f i) = ∏ i' : T', ψ i' (f (e.symm i').1) := by
    rw [← prod_filter_of_ne (p := fun i : T => P i) fun i _ hne => by_contra fun hi =>
      hne (by rw [h0 i i.2 hi, hfp i hi, ite_eq_left rfl]),
      ← prod_subtype_eq_prod_filter, subtype_univ, ← Fintype.prod_equiv e (fun x : {i : T // P i} => φ x.1 (f x.1))
        (fun i' : T' => ψ i' (f (e.symm i').1)) fun x => by rw [Equiv.symm_apply_apply, h1 x.1 x.1.2 x.2]; rfl]
  dsimp only; rw [hsup, hprod]

private theorem subtype_mem_child {H : Fs X} (hH : IsHierarchy H)
    {S A B : Finset X} (hA : A ∈ H) (hB : B ∈ childClusters H A) (hBS : (B ∩ S).Nonempty)
    (hne : sub S B ≠ sub S A) : sub S B ∈ childClusters (restrictClusters S H) (sub S A) := by
  obtain ⟨hBH, hBA, hBmax⟩ := mem_childClusters.1 hB
  refine mem_childClusters.2 ⟨mem_image.2 ⟨B, mem_filter.2 ⟨hBH, hBS⟩, rfl⟩,
    (subtype_mono hBA.subset).ssubset_of_ne hne, fun E' hE' hBE' hE'A => ?_⟩
  obtain ⟨E, hEf, rfl⟩ := mem_image.1 hE'; have hE := (mem_filter.1 hEf).1
  obtain ⟨x, hx⟩ := subtype_nonempty_iff.2 hBS; have hxB := mem_subtype.1 hx; have hxE := mem_subtype.1 (hBE'.subset hx)
  rcases hH.subset_or_subset_of_mem hE hA hxE (hBA.subset hxB) with hEA | hAE
  · rcases hH.subset_or_subset_of_mem hE hBH hxE hxB with hEB | hBE
    · exact not_subset_of_ssubset hBE' (subtype_mono hEB)
    · exact hBmax E hE (hBE.ssubset_of_ne fun e => lt_irrefl _ (e ▸ hBE')) (hEA.ssubset_of_ne fun e => lt_irrefl _ (e ▸ hE'A))
  · exact not_subset_of_ssubset hE'A (subtype_mono hAE)

private theorem forestDist_eq_empty {H : Fs X} (hH : IsHierarchy H) (len : Finset X → ℝ)
    {s : L → X} {B : Finset X} (hB : B ∈ H) (hs : ∀ l, s l ∉ B) (G : Fs L) :
    forestDist H len s B G = if G = ∅ then 1 else 0 := by
  have hz G (hG : G ≠ ∅) : forestDist H len s B G = 0 := by_contra fun h => by
    obtain ⟨hGf, -, hlin⟩ := forestDist_support hH len s hB h
    obtain ⟨C, hC⟩ := nonempty_iff_ne_empty.2 hG; obtain ⟨l, hl⟩ := hGf.1 C hC
    exact hs l (by simpa [hlin] using subset_lineages hC hl)
  rcases eq_or_ne G ∅ with rfl | hG
  · have hsum := forestDist_sum hH len s hB
    rw [← sum_erase_add _ _ (mem_univ ∅), sum_eq_zero fun G hG => hz G (ne_of_mem_erase hG), zero_add] at hsum
    simpa using hsum
  · rw [ite_eq_right hG]; exact hz G hG

private theorem enteringDist_chain {H : Fs X} (hH : IsHierarchy H) (len : Finset X → ℝ)
    {S : Finset X} {s : L → X} (hs : ∀ l, s l ∈ S) {A B₀ : Finset X}
    (hB₀ : B₀ ∈ childClusters H A) (htr : sub S B₀ = sub S A) (F : Fs L) :
    enteringDist H len s A F = forestDist H len s B₀ F := by
  have hSF : sampledForest s A = sampledForest s B₀ := by
    unfold sampledForest; congr 1; ext l; simp [(mem_iff_of_subtype_eq htr (hs l)).symm]
  rw [enteringDist, hSF, sum_pi_reindex (T' := {B₀}) (· = B₀) id
    (fun _ _ h => mem_singleton.2 h) (fun _ _ _ _ h1 h2 _ => h1.trans h2.symm)
    (fun _ h => ⟨B₀, hB₀, rfl, (mem_singleton.1 h).symm⟩) (forestDist H len s) (forestDist H len s)
    (fun B hB hne => forestDist_eq_empty hH len (mem_childClusters.1 hB).1 fun l hl =>
      disjoint_left.1 (hH.disjoint_of_mem_childClusters hB hB₀ hne) hl
        ((mem_iff_of_subtype_eq htr (hs l)).2 ((mem_childClusters.1 hB).2.1.subset hl)))
    (fun _ _ _ => rfl),
    Fintype.sum_equiv (Equiv.funUnique ({B₀} : Fs X) (Fs L)) _
      (fun F₀ => if F₀ ∪ sampledForest s B₀ = F then forestDist H len s B₀ F₀ else 0)
      fun g => by rw [Fintype.prod_unique, univ_unique, sup_singleton]; rfl,
    sum_congr rfl fun F₀ _ => show (if F₀ ∪ sampledForest s B₀ = F then forestDist H len s B₀ F₀ else 0) =
      if F₀ = F then forestDist H len s B₀ F₀ else 0 by
      by_cases h0 : forestDist H len s B₀ F₀ = 0; · simp [h0]
      · rw [union_eq_left.2 (forestDist_support hH len s (mem_childClusters.1 hB₀).1 h0).2.1]]
  simp

private noncomputable def chainLen (σ : SpeciesTree X) (S A : Finset X) : ℝ :=
  ∑ A' ∈ σ.clusters with A' ⊆ A ∧ sub S A' = sub S A, σ.length A'

private theorem enteringDist_restrict (σ : SpeciesTree X) {S : Finset X} (hS : S.Nonempty)
    (s : L → S) {A : Finset X} (hA : A ∈ σ.clusters)
    (hbot : ∀ B ∈ childClusters σ.clusters A, sub S B ≠ sub S A)
    (ih : ∀ B ∈ childClusters σ.clusters A, (B ∩ S).Nonempty → ∀ G,
      forestDist σ.clusters σ.length (fun l => (s l : X)) B G =
        ∑ F, enteringDist (σ.restrict S hS).clusters (σ.restrict S hS).length s (sub S B) F *
          kingmanTransition (chainLen σ S B) F G) (F : Fs L) :
    enteringDist σ.clusters σ.length (fun l => (s l : X)) A F =
      enteringDist (σ.restrict S hS).clusters (σ.restrict S hS).length s (sub S A) F := by
  let σ' := σ.restrict S hS; have hH := σ.isHierarchy; have hH' := σ'.isHierarchy
  have hSF : sampledForest (fun l => (s l : X)) A = sampledForest s (sub S A) := by
    unfold sampledForest; congr 1; ext l; simp [mem_subtype]
  unfold enteringDist; rw [hSF]
  refine sum_pi_reindex (fun B => (B ∩ S).Nonempty) (sub S)
    (fun B hB hBS => subtype_mem_child hH hA hB hBS (hbot B hB))
    (fun B₁ hB₁ B₂ hB₂ hB₁S _ h => by_contra fun hne => let ⟨x, hx⟩ := subtype_nonempty_iff.2 hB₁S
      disjoint_left.1 (hH.disjoint_of_mem_childClusters hB₁ hB₂ hne) (mem_subtype.1 hx) (mem_subtype.1 (show x ∈ sub S B₂ from h ▸ hx)))
    (fun D hD => by
      obtain ⟨hDH, hDA, -⟩ := mem_childClusters.1 hD
      obtain ⟨x, hx⟩ := hH'.2.2.1 D hDH; obtain ⟨y, hyA, hyD⟩ := exists_of_ssubset hDA
      have hA2 : 2 ≤ #A := one_lt_card.2 ⟨x, mem_subtype.1 (hDA.subset hx), y, mem_subtype.1 hyA, fun h => hyD (Subtype.ext h ▸ hx)⟩
      obtain ⟨B, hB, hxB⟩ := hH.exists_mem_childClusters hA2 (mem_subtype.1 (hDA.subset hx))
      have hBS : (B ∩ S).Nonempty := ⟨x, mem_inter.2 ⟨hxB, x.2⟩⟩
      exact ⟨B, hB, hBS, by_contra fun hne => disjoint_left.1
        (hH'.disjoint_of_mem_childClusters (subtype_mem_child hH hA hB hBS (hbot B hB)) hD hne) (mem_subtype.2 hxB) hx⟩)
    (forestDist σ.clusters σ.length (fun l => (s l : X))) (forestDist σ'.clusters σ'.length s)
    (fun B hB hBS => forestDist_eq_empty hH σ.length (mem_childClusters.1 hB).1 fun l hl => hBS ⟨s l, mem_inter.2 ⟨hl, (s l).2⟩⟩)
    (fun B hB hBS => funext fun G => ?_) _ F
  have hBc := subtype_mem_child hH hA hB hBS (hbot B hB)
  have hBu : sub S B ≠ univ := fun h => not_subset_of_ssubset (h ▸ (mem_childClusters.1 hBc).2.1) (subset_univ _)
  have htop : σ.clusters.filter (fun A' => A' ≠ univ ∧ sub S A' = sub S B) =
      σ.clusters.filter (fun A' => A' ⊆ B ∧ sub S A' = sub S B) := by
    obtain ⟨hBH, hBA, hBmax⟩ := mem_childClusters.1 hB
    ext A'; simp only [mem_filter]
    refine ⟨fun ⟨hA'H, _, htr⟩ => ⟨hA'H, ?_, htr⟩, fun ⟨hA'H, hA'B, htr⟩ => ⟨hA'H, fun h => not_subset_of_ssubset hBA ((h ▸ hA'B).trans' (subset_univ A)), htr⟩⟩
    obtain ⟨x, hx⟩ := subtype_nonempty_iff.2 hBS; have hxB := mem_subtype.1 hx; have hxA' := mem_subtype.1 (show x ∈ sub S A' from htr.symm ▸ hx)
    refine (hH.subset_or_subset_of_mem hA'H hBH hxA' hxB).elim id fun hBA' => hBA'.eq_or_ssubset.elim (· ▸ subset_rfl) fun hBA' => False.elim ?_
    rcases hH.subset_or_subset_of_mem hA'H hA hxA' (hBA.subset hxB) with hA'A | hAA'
    · exact hA'A.eq_or_ssubset.elim (fun e => hbot B hB (e ▸ htr.symm)) (hBmax A' hA'H hBA')
    · exact hbot B hB (subset_antisymm (subtype_mono hBA.subset) (htr ▸ subtype_mono hAA'))
  rw [ih B hB hBS G, forestDist_eq_sum_entering, populationKernel, ite_eq_right hBu]
  show _ = ∑ F, _ * kingmanTransition (σ.restrictLength S _) F G; rw [SpeciesTree.restrictLength, chainLen, htop]

private theorem marg_prune (σ : SpeciesTree X) {S : Finset X} (hS : S.Nonempty) (s : L → S)
    {A : Finset X} (hA : A ∈ σ.clusters) (hAS : (A ∩ S).Nonempty) (G : Fs L) :
    forestDist σ.clusters σ.length (fun l => (s l : X)) A G =
      ∑ F, enteringDist (σ.restrict S hS).clusters (σ.restrict S hS).length s (sub S A) F *
        (if A = univ then kingmanAbsorption else kingmanTransition (chainLen σ S A)) F G := by
  set σ' := σ.restrict S hS; have hH := σ.isHierarchy
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [forestDist_eq_sum_entering]
  by_cases hc : ∃ B₀ ∈ childClusters σ.clusters A, sub S B₀ = sub S A
  · obtain ⟨B₀, hB₀, htr⟩ := hc; obtain ⟨hB₀H, hB₀A, -⟩ := mem_childClusters.1 hB₀
    have hB₀S : (B₀ ∩ S).Nonempty := subtype_nonempty_iff.1 (show (sub S B₀).Nonempty from htr ▸ subtype_nonempty_iff.2 hAS)
    have hB₀u : B₀ ≠ univ := fun h => not_subset_of_ssubset (h ▸ hB₀A) (subset_univ A)
    have h1 F : enteringDist σ.clusters σ.length (fun l => (s l : X)) A F =
        ∑ F₀, enteringDist σ'.clusters σ'.length s (sub S B₀) F₀ * kingmanTransition (chainLen σ S B₀) F₀ F := by
      rw [enteringDist_chain hH σ.length (fun l => (s l).2) hB₀ htr, ih B₀ hB₀A hB₀H hB₀S F, ite_eq_right hB₀u]
    simp_rw [h1, sum_mul]; rw [sum_comm]; unfold populationKernel; split_ifs with hAu
    · refine sum_congr rfl fun F₀ _ => by
        rw [htr]; by_cases h0 : enteringDist σ'.clusters σ'.length s (sub S A) F₀ = 0
        · simp [h0]
        · simp_rw [mul_assoc, ← mul_sum]; rw [kingmanTransition_mul_kingmanAbsorption (enteringDist_support σ'.isHierarchy _ s h0).1]
    · have hchain : σ.clusters.filter (fun A' => A' ⊆ A ∧ sub S A' = sub S A) =
          insert A (σ.clusters.filter fun A' => A' ⊆ B₀ ∧ sub S A' = sub S B₀) := by
        ext A'; simp only [mem_insert, mem_filter]
        refine ⟨fun ⟨hA'H, hA'A, htr'⟩ => hA'A.eq_or_ssubset.elim .inl fun hA'A => .inr ⟨hA'H, ?_, htr'.trans htr.symm⟩,
          fun h => h.elim (fun e => e.symm ▸ ⟨hA, subset_rfl, rfl⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, h2.trans hB₀A.subset, h3.trans htr⟩⟩
        obtain ⟨B, hB, hA'B⟩ := hH.exists_mem_childClusters_superset hA'H hA'A; obtain ⟨x, hx⟩ := subtype_nonempty_iff.2 hAS
        have hBB₀ : B = B₀ := by_contra fun hne => disjoint_left.1 (hH.disjoint_of_mem_childClusters hB hB₀ hne)
          (hA'B (mem_subtype.1 (show x ∈ sub S A' from htr'.symm ▸ hx))) (mem_subtype.1 (show x ∈ sub S B₀ from htr.symm ▸ hx))
        exact hBB₀ ▸ hA'B
      rw [show chainLen σ S A = σ.length A + chainLen σ S B₀ by
        rw [chainLen, chainLen, hchain, sum_insert fun h => not_subset_of_ssubset hB₀A (mem_filter.1 h).2.1]]
      exact sum_congr rfl fun F₀ _ => by
        rw [htr, add_comm, kingmanTransition_add, Matrix.mul_apply, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · push Not at hc
    have hent := enteringDist_restrict σ hS s hA hc fun B hB hBS G => by
      rw [ih B (mem_childClusters.1 hB).2.1 (mem_childClusters.1 hB).1 hBS G,
        ite_eq_right fun h : B = univ => not_subset_of_ssubset (h ▸ (mem_childClusters.1 hB).2.1) (subset_univ A)]
    unfold populationKernel; split_ifs with hAu
    · simp_rw [hent]; rfl
    · have hbot : σ.clusters.filter (fun A' => A' ⊆ A ∧ sub S A' = sub S A) = {A} := by
        ext A'; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hA'H, hA'A, htr'⟩ => by_contra fun hne =>
          let ⟨B, hB, hA'B⟩ := hH.exists_mem_childClusters_superset hA'H (hA'A.ssubset_of_ne hne)
          hc B hB (subset_antisymm (subtype_mono (mem_childClusters.1 hB).2.1.subset) (htr' ▸ subtype_mono hA'B)),
          fun e => e.symm ▸ ⟨hA, subset_rfl, rfl⟩⟩
      rw [chainLen, hbot, sum_singleton]; simp_rw [hent]; rfl

theorem SpeciesTree.rootedDist_restrict (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty)
    (s : L → S) (G : Finset (Finset L)) :
    (σ.restrict S hS).rootedDist s G = σ.rootedDist (fun l => (s l : X)) G := by
  unfold SpeciesTree.rootedDist
  rw [marg_prune σ hS s σ.univ_mem (by simpa using hS) G, ite_eq_left rfl, show sub S univ = univ from subtype_univ _,
    forestDist_eq_sum_entering, show populationKernel (L := L) (σ.restrict S hS).length univ = kingmanAbsorption by simp [populationKernel]]

def restrictUnrooted (e : L' ↪ L) (T : Finset (Finset L)) : Finset (Finset L') :=
  (T.filter fun A => (∃ l, e l ∈ A) ∧ ∃ l, e l ∉ A).image fun A => univ.filter fun l => e l ∈ A

theorem SpeciesTree.unrootedDist_comp_embedding (σ : SpeciesTree X) (s : L → X) (e : L' ↪ L)
    (T' : Finset (Finset L')) :
    σ.unrootedDist (s ∘ e) T' = ∑ T, if restrictUnrooted e T = T' then σ.unrootedDist s T else 0 := by
  have htrc A : (tr e A)ᶜ = tr e Aᶜ := by ext l; simp [tr]
  have htrne {A : Finset L} : tr e A ≠ univ ↔ ∃ l, e l ∉ A := by rw [ne_eq, eq_univ_iff_forall]; simp [tr]
  have hne {A : Finset L} (h : ∃ l, e l ∉ A) : A ≠ univ := fun e => let ⟨_, hl⟩ := h; hl (e ▸ mem_univ _)
  have hur G : unroot (restrictForest e G) = restrictUnrooted e (unroot G) := by
    ext D; simp only [mem_unroot, restrictUnrooted, mem_image, mem_filter]; constructor
    · rintro (⟨hD, hDu⟩ | ⟨hD, hDu⟩)
      · obtain ⟨A, hA, hAm, rfl⟩ := (mem_rF e).1 hD; have ho := htrne.1 hDu
        exact ⟨A, ⟨.inl ⟨hA, hne ho⟩, hAm, ho⟩, rfl⟩
      · obtain ⟨A, hA, hAm, hAD⟩ := (mem_rF e).1 hD; have ho := htrne.1 (hAD ▸ hDu)
        exact ⟨Aᶜ, ⟨.inr (by rw [compl_compl]; exact ⟨hA, hne ho⟩),
          by simpa using ho, by simpa using hAm⟩, by show tr e Aᶜ = D; rw [← htrc, hAD, compl_compl]⟩
    · rintro ⟨A, ⟨⟨hA, -⟩ | ⟨hA, -⟩, hAm, ho⟩, rfl⟩
      · exact .inl ⟨(mem_rF e).2 ⟨A, hA, hAm, rfl⟩, htrne.2 ho⟩
      · rw [htrc]; exact .inr ⟨(mem_rF e).2 ⟨Aᶜ, hA, by simpa using ho, rfl⟩, htrne.2 (by simpa using hAm)⟩
  unfold SpeciesTree.unrootedDist
  simp_rw [show ∀ G', σ.rootedDist (s ∘ e) G' = ∑ G, if restrictForest e G = G' then σ.rootedDist s G else 0 from
    forestDist_comp_embedding σ.isHierarchy σ.length s e σ.univ_mem]
  rw [sum_ite_comp (restrictForest e) unroot (σ.rootedDist s) T',
    sum_ite_comp unroot (restrictUnrooted e) (σ.rootedDist s) T']
  simp_rw [hur]

theorem unrootedDist_restrict_eq {σ σ' : SpeciesTree X}
    (h : σ.unrootedDist id = σ'.unrootedDist id) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).unrootedDist id = (σ'.restrict S hS).unrootedDist id := by
  have lem (τ : SpeciesTree X) T' : (τ.restrict S hS).unrootedDist id T' =
      ∑ T, if restrictUnrooted (Function.Embedding.subtype (· ∈ S)) T = T' then τ.unrootedDist id T else 0 := by
    rw [show (τ.restrict S hS).unrootedDist id T' = τ.unrootedDist (id ∘ Function.Embedding.subtype (· ∈ S)) T' by
      unfold SpeciesTree.unrootedDist; simp_rw [τ.rootedDist_restrict S hS id]; rfl, τ.unrootedDist_comp_embedding]
  funext T'; rw [lem σ T', lem σ' T', h]

end ADR11
