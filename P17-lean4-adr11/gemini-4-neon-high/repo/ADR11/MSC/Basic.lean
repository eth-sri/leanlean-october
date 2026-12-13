module

public import ADR11.Coalescent.Outcome

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

theorem SpeciesTree.isHierarchy (σ : SpeciesTree X) : IsHierarchy σ.clusters :=
  ⟨σ.univ_mem, σ.singleton_mem, σ.nonempty_of_mem, σ.laminar⟩

noncomputable def enteringDist (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (A : Finset X) (F : Finset (Finset L)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset L),
    if univ.sup f ∪ sampledForest s A = F then ∏ B : childClusters H A, forestDist H len s B (f B)
    else 0

noncomputable def unrootedDistOf (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (T : Finset (Finset L)) : ℝ :=
  ∑ G, if unroot G = T then forestDist H len s univ G else 0

theorem SpeciesTree.unrootedDist_eq_unrootedDistOf (σ : SpeciesTree X) (s : L → X) :
    σ.unrootedDist s = unrootedDistOf σ.clusters σ.length s := rfl

theorem forestDist_eq_sum_entering (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (A : Finset X) (G : Finset (Finset L)) :
    forestDist H len s A G = ∑ F, enteringDist H len s A F * populationKernel len A F G := by
  rw [forestDist]; unfold enteringDist; simp_rw [sum_mul]; rw [sum_comm]; simp_rw [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem forestDist_of_childClusters_eq_empty {H : Finset (Finset X)} {len : Finset X → ℝ}
    {s : L → X} {A : Finset X} (h : childClusters H A = ∅) (G : Finset (Finset L)) :
    forestDist H len s A G = populationKernel len A (sampledForest s A) G := by
  rw [forestDist]; have : IsEmpty (childClusters H A) := by rw [h]; infer_instance
  rw [Fintype.sum_unique]; simp

theorem forestDist_of_childClusters_eq_pair {H : Finset (Finset X)} {len : Finset X → ℝ}
    {s : L → X} {A B C : Finset X} (h : childClusters H A = {B, C}) (hBC : B ≠ C)
    (G : Finset (Finset L)) :
    forestDist H len s A G =
      ∑ F₁, ∑ F₂, forestDist H len s B F₁ * forestDist H len s C F₂ *
        populationKernel len A (F₁ ∪ F₂ ∪ sampledForest s A) G := by
  rw [forestDist]
  let e : Finset (Finset L) × Finset (Finset L) ≃ (childClusters H A → Finset (Finset L)) :=
    { toFun := fun p D => if D.1 = B then p.1 else p.2
      invFun := fun f => (f ⟨B, h ▸ by simp⟩, f ⟨C, h ▸ by simp⟩)
      left_inv := fun _ => by simp [hBC.symm]
      right_inv := fun f => funext fun ⟨D, hD⟩ => by
        rw [h] at hD; rcases mem_insert.1 hD with rfl | hD <;> simp_all [hBC.symm] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun F₁ _ => sum_congr rfl fun F₂ _ => ?_
  simp only [e, Equiv.coe_fn_mk]; congr 1
  · rw [prod_coe_sort (childClusters H A) (fun D => forestDist H len s D (if D = B then F₁ else F₂)),
      h, prod_pair hBC]; simp [hBC.symm]
  · congr 2; rw [univ_eq_attach, sup_attach (childClusters H A) (fun D => if D = B then F₁ else F₂),
      h, sup_insert, sup_singleton]; simp [hBC.symm]

theorem mem_childClusters {H : Finset (Finset X)} {A B : Finset X} :
    B ∈ childClusters H A ↔ B ∈ H ∧ B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A := mem_filter

theorem IsHierarchy.childClusters_singleton {H : Finset (Finset X)} (hH : IsHierarchy H) (x : X) :
    childClusters H {x} = ∅ := filter_eq_empty_iff.2 fun _ hB ⟨hBx, _⟩ =>
  not_nonempty_empty (ssubset_singleton_iff.1 hBx ▸ hH.2.2.1 _ hB)

theorem IsHierarchy.disjoint_of_mem_childClusters {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A B C : Finset X} (hB : B ∈ childClusters H A) (hC : C ∈ childClusters H A) (hBC : B ≠ C) :
    Disjoint B C := by
  rw [mem_childClusters] at hB hC
  rcases hH.2.2.2 B hB.1 C hC.1 with h | h | h
  · exact absurd hC.2.1 (hB.2.2 C hC.1 (lt_of_le_of_ne h hBC))
  · exact absurd hB.2.1 (hC.2.2 B hB.1 (lt_of_le_of_ne h hBC.symm))
  · exact h

omit [Fintype X] in
theorem mem_sampledForest {s : L → X} {A : Finset X} {C : Finset L} :
    C ∈ sampledForest s A ↔ ∃ l, s l ∈ A ∧ {l} = C := by simp [sampledForest]

omit [Fintype X] in
theorem singleton_mem_sampledForest {s : L → X} {A : Finset X} {l : L} :
    {l} ∈ sampledForest s A ↔ s l ∈ A := by simp [sampledForest]

private theorem isForest_entering {H : Finset (Finset X)} (hH : IsHierarchy H) {s : L → X}
    {A : Finset X} (f : childClusters H A → Finset (Finset L))
    (hf : ∀ B, IsForest (f B) ∧ lineages (f B) = univ.filter (fun l => s l ∈ (B : Finset X))) :
    IsForest (univ.sup f ∪ sampledForest s A) ∧
      sampledForest s A ⊆ univ.sup f ∪ sampledForest s A ∧
      lineages (univ.sup f ∪ sampledForest s A) = univ.filter (fun l => s l ∈ A) := by
  have hsub (B : childClusters H A) {C} (hC : C ∈ f B) {l} (hl : l ∈ C) : s l ∈ (B : Finset X) := by
    simpa [(hf B).2] using (mem_lineages.2 ⟨C, hC, hl⟩ : l ∈ lineages (f B))
  have hsing (l : L) (D : Finset L) : {l} ⊆ D ∨ D ⊆ {l} ∨ Disjoint {l} D := by by_cases h : l ∈ D <;> simp [h]
  refine ⟨⟨fun C hC => (mem_union.1 hC).elim (fun h => let ⟨B, _, hCB⟩ := mem_sup.1 h; (hf B).1.1 C hCB)
      ((isForest_sampledForest s A).1 C), fun C hC D hD => ?_⟩, subset_union_right, ?_⟩
  · rcases mem_union.1 hD with hD | hD
    · rcases mem_union.1 hC with hC | hC
      · obtain ⟨B, -, hCB⟩ := mem_sup.1 hC; obtain ⟨B', -, hDB'⟩ := mem_sup.1 hD
        rcases eq_or_ne B B' with rfl | hne
        · exact (hf B).1.2 C hCB D hDB'
        · exact .inr (.inr (disjoint_left.2 fun l hlC hlD => disjoint_left.1
            (hH.disjoint_of_mem_childClusters B.2 B'.2 (mt Subtype.ext hne)) (hsub B hCB hlC) (hsub B' hDB' hlD)))
      · obtain ⟨l, -, rfl⟩ := mem_sampledForest.1 hC; exact hsing l D
    · obtain ⟨l, -, rfl⟩ := mem_sampledForest.1 hD
      rcases hsing l C with h | h | h; exacts [.inr (.inl h), .inl h, .inr (.inr h.symm)]
  · ext l; rw [mem_lineages, mem_filter]
    refine ⟨fun ⟨C, hC, hlC⟩ => ⟨mem_univ _, (mem_union.1 hC).elim
        (fun h => let ⟨B, _, hCB⟩ := mem_sup.1 h; (mem_childClusters.1 B.2).2.1.1 (hsub B hCB hlC))
        (fun h => let ⟨l', hl', e⟩ := mem_sampledForest.1 h; mem_singleton.1 (e ▸ hlC) ▸ hl')⟩,
      fun ⟨_, h⟩ => ⟨{l}, mem_union_right _ (singleton_mem_sampledForest.2 h), mem_singleton_self l⟩⟩

theorem forestDist_support {H : Finset (Finset X)} (hH : IsHierarchy H) (len : Finset X → ℝ)
    (s : L → X) {A : Finset X} (hA : A ∈ H) {G : Finset (Finset L)}
    (hG : forestDist H len s A G ≠ 0) :
    IsForest G ∧ sampledForest s A ⊆ G ∧ lineages G = univ.filter (fun l => s l ∈ A) := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [forestDist] at hG; obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hG
  obtain ⟨hF, hSF, hLF⟩ := isForest_entering hH f fun B =>
    let ⟨h1, _, h3⟩ := ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hf) B (mem_univ _)); ⟨h1, h3⟩
  have hK := right_ne_zero_of_mul hf
  unfold populationKernel at hK; split_ifs at hK with hAu
  · rw [kingmanAbsorption_apply hF] at hK; split_ifs at hK with h0 h1 h2
    · subst h1; exact ⟨hF, hSF, hLF⟩
    · exact absurd rfl hK
    · obtain ⟨h1, h2, h3, -⟩ := jumpMatrix_pow_support hF hK; exact ⟨h1, hSF.trans h2, h3.trans hLF⟩
    · exact absurd rfl hK
  · rw [kingmanTransition_apply hF] at hK
    obtain ⟨h1, h2, h3, -⟩ := jumpMatrix_pow_support hF (right_ne_zero_of_mul hK)
    exact ⟨h1, hSF.trans h2, h3.trans hLF⟩

theorem enteringDist_support {H : Finset (Finset X)} (hH : IsHierarchy H) (len : Finset X → ℝ)
    (s : L → X) {A : Finset X} {F : Finset (Finset L)} (hF : enteringDist H len s A F ≠ 0) :
    IsForest F ∧ sampledForest s A ⊆ F ∧ lineages F = univ.filter (fun l => s l ∈ A) := by
  obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hF
  split_ifs at hf with hfF
  · subst hfF
    exact isForest_entering hH f fun B =>
      let ⟨h1, _, h3⟩ := forestDist_support hH len s (mem_childClusters.1 B.2).1
        (prod_ne_zero_iff.1 hf B (mem_univ _)); ⟨h1, h3⟩
  · exact absurd rfl hf

theorem forestDist_nonneg_of_ne_univ {H : Finset (Finset X)} (hH : IsHierarchy H)
    {len : Finset X → ℝ} (hlen : ∀ A ∈ H, A ≠ univ → 0 ≤ len A) (s : L → X) {A : Finset X}
    (hA : A ∈ H) (G : Finset (Finset L)) : 0 ≤ forestDist H len s A G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [forestDist_eq_sum_entering]; refine sum_nonneg fun F _ => ?_
  rcases eq_or_ne (enteringDist H len s A F) 0 with h0 | hne
  · simp [h0]
  · refine mul_nonneg (sum_nonneg fun f _ => by
        split_ifs
        · exact prod_nonneg fun B _ => ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1 _
        · rfl) ?_
    have hF := (enteringDist_support hH len s hne).1
    unfold populationKernel; split_ifs with hAu
    · exact kingmanAbsorption_nonneg hF G
    · exact kingmanTransition_nonneg (hlen A hA hAu) _ G

theorem forestDist_sum {H : Finset (Finset X)} (hH : IsHierarchy H) (len : Finset X → ℝ)
    (s : L → X) {A : Finset X} (hA : A ∈ H) : ∑ G, forestDist H len s A G = 1 := by
  induction A using Finset.strongInduction with
  | H A ih =>
  simp_rw [forestDist_eq_sum_entering]; rw [sum_comm]; simp_rw [← mul_sum]
  have hK F : enteringDist H len s A F * ∑ G, populationKernel len A F G = enteringDist H len s A F := by
    rcases eq_or_ne (enteringDist H len s A F) 0 with h0 | hne
    · simp [h0]
    · have hF := (enteringDist_support hH len s hne).1
      unfold populationKernel; split_ifs <;> simp [kingmanAbsorption_sum hF, kingmanTransition_sum hF]
  simp_rw [hK, enteringDist]; rw [sum_comm]; simp_rw [sum_ite_eq, mem_univ, ite_true]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun B _ => ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1

theorem IsHierarchy.exists_mem_childClusters {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A : Finset X} (hA : 2 ≤ #A) {x : X} (hx : x ∈ A) : ∃ B ∈ childClusters H A, x ∈ B := by
  have hxA : ({x} : Finset X) ⊂ A := (singleton_subset_iff.2 hx).ssubset_of_ne fun e => by simp [← e] at hA
  obtain ⟨B, hB, hmax⟩ := (H.filter fun C => x ∈ C ∧ C ⊂ A).exists_max_image card
    ⟨{x}, mem_filter.2 ⟨hH.2.1 x, mem_singleton_self x, hxA⟩⟩
  obtain ⟨hBH, hxB, hBA⟩ := mem_filter.1 hB
  exact ⟨B, mem_childClusters.2 ⟨hBH, hBA, fun C hC hBC hCA =>
    not_lt.2 (hmax C (mem_filter.2 ⟨hC, hBC.subset hxB, hCA⟩)) (card_lt_card hBC)⟩, hxB⟩

theorem IsHierarchy.two_le_card_childClusters {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A : Finset X} (hA : 2 ≤ #A) : 2 ≤ #(childClusters H A) := by
  by_contra hlt
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #A)
  obtain ⟨B, hB, -⟩ := hH.exists_mem_childClusters hA hx
  exact not_subset_of_ssubset (mem_childClusters.1 hB).2.1 fun y hy =>
    let ⟨C, hC, hyC⟩ := hH.exists_mem_childClusters hA hy
    (card_le_one_iff.1 (by omega : #(childClusters H A) ≤ 1) hC hB) ▸ hyC

theorem IsHierarchy.childClusters_eq_pair {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A B C : Finset X} (hB : B ∈ H) (hC : C ∈ H) (hBC : Disjoint B C) (hA : B ∪ C = A) :
    childClusters H A = {B, C} := by
  have hss {P Q} (hP : P ∈ H) (hQ : Q ∈ H) (hd : Disjoint P Q) (hu : P ∪ Q = A) : P ⊂ A :=
    (hu ▸ subset_union_left).ssubset_of_ne fun e =>
      let ⟨q, hq⟩ := hH.2.2.1 Q hQ; disjoint_left.1 hd (e.symm ▸ hu ▸ mem_union_right P hq) hq
  have hBA := hss hB hC hBC hA; have hCA := hss hC hB hBC.symm (union_comm B C ▸ hA)
  have hcov E (hE : E ∈ H) (hEA : E ⊂ A) : E ⊆ B ∨ E ⊆ C := by
    rcases hH.2.2.2 E hE B hB with h1 | h1 | h1
    · exact .inl h1
    · rcases hH.2.2.2 E hE C hC with h2 | h2 | h2
      · exact .inr h2
      · exact absurd (hA ▸ union_subset h1 h2) (not_subset_of_ssubset hEA)
      · exact .inl fun y hy => (mem_union.1 (hA ▸ hEA.subset hy)).resolve_right (disjoint_left.1 h2 hy)
    · exact .inr fun y hy => (mem_union.1 (hA ▸ hEA.subset hy)).resolve_left (disjoint_left.1 h1 hy)
  have hmem {P Q} (hP : P ∈ H) (hPA : P ⊂ A) (hd : Disjoint P Q) (hcov' : ∀ E ∈ H, E ⊂ A → E ⊆ P ∨ E ⊆ Q) :
      P ∈ childClusters H A := mem_childClusters.2 ⟨hP, hPA, fun D hD hPD hDA =>
    (hcov' D hD hDA).elim (not_subset_of_ssubset hPD) fun h =>
      let ⟨p, hp⟩ := hH.2.2.1 P hP; disjoint_left.1 hd hp (h (hPD.subset hp))⟩
  ext E; simp only [mem_insert, mem_singleton]
  refine ⟨fun h => ?_, fun h => h.elim (· ▸ hmem hB hBA hBC hcov) (· ▸ hmem hC hCA hBC.symm fun E hE hEA => (hcov E hE hEA).symm)⟩
  obtain ⟨hEH, hEA, hmax⟩ := mem_childClusters.1 h
  exact (hcov E hEH hEA).imp (fun h => h.eq_or_ssubset.resolve_right (hmax B hB · hBA))
    (fun h => h.eq_or_ssubset.resolve_right (hmax C hC · hCA))

theorem forestDist_singleton_of_card_le_one {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) {s : L → X} {x : X} (hx : #(univ.filter fun l => s l = x) ≤ 1)
    (G : Finset (Finset L)) :
    forestDist H len s {x} G = if G = sampledForest s {x} then 1 else 0 := by
  rw [forestDist_of_childClusters_eq_empty (hH.childClusters_singleton x)]
  have hF := isForest_sampledForest s ({x} : Finset X)
  have hk : #(roots (sampledForest s {x})) ≤ 1 :=
    (card_le_card (roots_subset _)).trans (card_image_le.trans (by simpa using hx))
  unfold populationKernel; by_cases hxu : ({x} : Finset X) = univ
  · rw [ite_eq_left hxu]
    exact tendsto_nhds_unique (tendsto_kingmanTransition hF G)
      (by simp_rw [kingmanTransition_of_card_roots_le_one hF hk]; exact tendsto_const_nhds)
  · rw [ite_eq_right hxu]; exact kingmanTransition_of_card_roots_le_one hF hk _ G

theorem forestDist_id_singleton {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) (x : X) (G : Finset (Finset X)) :
    forestDist H len id {x} G = if G = {{x}} then 1 else 0 := by
  rw [forestDist_singleton_of_card_le_one hH len (by simp [Finset.filter_eq']) G,
    show sampledForest (id : X → X) {x} = {{x}} by ext C; simp [sampledForest, eq_comm]]

theorem forestDist_congr_len {H : Finset (Finset X)} {len len' : Finset X → ℝ}
    (hlen : ∀ A ∈ H, A ≠ univ → len A = len' A) (s : L → X) {A : Finset X} (hA : A ∈ H)
    (G : Finset (Finset L)) : forestDist H len s A G = forestDist H len' s A G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [forestDist.eq_1 H len, forestDist.eq_1 H len']
  have hK : populationKernel (L := L) len A = populationKernel len' A := by
    unfold populationKernel; split_ifs with hAu; · rfl
    · rw [hlen A hA hAu]
  exact sum_congr rfl fun f _ => by
    rw [hK]; congr 1; exact prod_congr rfl fun B _ => ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1 _

theorem unrootedDist_nonneg (σ : SpeciesTree X) (s : L → X) (T : Finset (Finset L)) :
    0 ≤ σ.unrootedDist s T :=
  sum_nonneg fun G _ => by
    split_ifs; exacts [forestDist_nonneg_of_ne_univ σ.isHierarchy (fun A hA hAu => (σ.length_pos A hA hAu).le) s σ.univ_mem G, le_rfl]

theorem unrootedDist_sum (σ : SpeciesTree X) (s : L → X) : ∑ T, σ.unrootedDist s T = 1 := by
  unfold SpeciesTree.unrootedDist SpeciesTree.rootedDist; rw [sum_comm]; simp_rw [sum_ite_eq, mem_univ, ite_true]
  exact forestDist_sum σ.isHierarchy σ.length s σ.univ_mem

end ADR11
