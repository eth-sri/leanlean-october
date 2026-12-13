module

public import ADR11.Computation.FiveTaxa
public import ADR11.Nonbinary
public import ADR11.Nonbinary.FourTaxa

@[expose] public section

namespace ADR11

open Finset Real

private noncomputable def eVal (σ : SpeciesTree (Fin 5)) (A : Finset (Fin 5)) : ℝ :=
  if A ∈ σ.clusters then exp (-σ.length A) else 1

private lemma eVal_eq (σ : SpeciesTree (Fin 5)) (A : Finset (Fin 5)) :
    exp (-(if A ∈ σ.clusters then σ.length A else 0)) = eVal σ A := by
  unfold eVal; split_ifs <;> simp

private lemma eVal_pos (σ : SpeciesTree (Fin 5)) (A : Finset (Fin 5)) : 0 < eVal σ A := by
  unfold eVal; split_ifs <;> positivity

private lemma eVal_le_one (σ : SpeciesTree (Fin 5)) (A : Finset (Fin 5)) (hAu : A ≠ univ) :
    eVal σ A ≤ 1 := by
  unfold eVal; split_ifs with h
  · exact (exp_lt_one_iff.2 (neg_lt_zero.2 (σ.length_pos A h hAu))).le
  · exact le_rfl

private lemma eVal_lt_one_iff (σ : SpeciesTree (Fin 5)) (A : Finset (Fin 5)) (hAu : A ≠ univ) :
    eVal σ A < 1 ↔ A ∈ σ.clusters := by
  unfold eVal; split_ifs with h
  · exact iff_of_true (exp_lt_one_iff.2 (neg_lt_zero.2 (σ.length_pos A h hAu))) h
  · simp [h]

private def dot : List ℚ → List ℝ → ℝ
  | c :: cs, v :: vs => (c : ℝ) * v + dot cs vs
  | _, _ => 0

private lemma evalPoly_zip {n : ℕ} (ℓ : Finset (Fin n) → ℝ) :
    ∀ (cs : List ℚ) (ms : List (List (ℕ × ℕ))),
      Computation.evalPoly ℓ (cs.zip ms) = dot cs (ms.map (Computation.monoVal ℓ))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, m :: ms => by simp [dot, evalPoly_zip ℓ cs ms]

private lemma lim_u_of_sub (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H)
    (cs : ℕ → List ℚ) (ms : List (List (ℕ × ℕ)))
    (hP : ∀ τ : SpeciesTree (Fin 5), τ.clusters = H → ∀ i ∈ Icc 1 15,
      u τ i = Computation.evalPoly τ.length ((cs i).zip ms))
    {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = dot (cs i) (ms.map (Computation.monoVal fun A => if A ∈ σ.clusters then σ.length A else 0)) := by
  have hm (m : List (ℕ × ℕ)) : Continuous fun ε : ℝ =>
      Computation.monoVal (fun A => if A ∈ σ.clusters then σ.length A else ε) m := by
    induction m with
    | nil => exact continuous_const
    | cons p t ih => exact ((lim_continuous_length σ (Computation.decC 5 p.1)).neg.rexp.pow p.2).mul ih
  have hp (P : List (ℚ × List (ℕ × ℕ))) : Continuous fun ε : ℝ =>
      Computation.evalPoly (fun A => if A ∈ σ.clusters then σ.length A else ε) P := by
    induction P with
    | nil => exact continuous_const
    | cons t l ih => exact (continuous_const.mul (hm t.2)).add ih
  rw [← evalPoly_zip]
  exact lim_unrootedDist_eq σ hH hsub (T5 i) (fun ℓ => Computation.evalPoly ℓ ((cs i).zip ms))
    (fun τ hτ => hP τ hτ i hi) (hp _).continuousAt

private noncomputable def balF (i : ℕ) (X Y Z : ℝ) : ℝ :=
  dot (Computation.bal5C i) [1, X, Y * Z, X * Y * Z, X * Y ^ 3 * Z]

private noncomputable def catF (i : ℕ) (X Y Z : ℝ) : ℝ :=
  dot (Computation.cat5C i) [1, X, Y, X * Y, X * Y ^ 3, X * Y ^ 3 * Z ^ 6]

private noncomputable def pseF (i : ℕ) (X Y Z : ℝ) : ℝ :=
  dot (Computation.pse5C i) [1, X, Y, X * Y, X * Y * Z ^ 6]

private lemma u_sub_bal (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters ⊆ balanced5) {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = balF i (eVal σ {0, 1}) (eVal σ {0, 1, 2}) (eVal σ {3, 4}) := by
  rw [lim_u_of_sub σ (by unfold IsHierarchy; decide) hσ _ _ (fun τ hτ _ hj => Computation.u_bal5 τ hτ hj) hi]
  simp [balF, Computation.bal5M, Computation.decC_5.1, Computation.decC_5.2.1, Computation.decC_5.2.2.2.1, eVal_eq, mul_assoc]

private lemma u_sub_cat (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters ⊆ caterpillar5) {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = catF i (eVal σ {0, 1}) (eVal σ {0, 1, 2}) (eVal σ {0, 1, 2, 3}) := by
  rw [lim_u_of_sub σ (by unfold IsHierarchy; decide) hσ _ _ (fun τ hτ _ hj => Computation.u_cat5 τ hτ hj) hi]
  simp [catF, Computation.cat5M, Computation.decC_5.1, Computation.decC_5.2.1, Computation.decC_5.2.2.1, eVal_eq, mul_assoc]

private lemma u_sub_pse (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters ⊆ pseudocaterpillar5) {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = pseF i (eVal σ {0, 1}) (eVal σ {3, 4}) (eVal σ {0, 1, 3, 4}) := by
  rw [lim_u_of_sub σ (by unfold IsHierarchy; decide) hσ _ _ (fun τ hτ _ hj => Computation.u_pseudo5 τ hτ hj) hi]
  simp [pseF, Computation.pse5M, Computation.decC_5.1, Computation.decC_5.2.2.2.1, Computation.decC_5.2.2.2.2, eVal_eq, mul_assoc]

private lemma bal_inj {X Y Z X' Y' Z' : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (_ : 0 < X') (hY' : 0 < Y') (_ : 0 < Z')
    (eq : ∀ i ∈ Icc 1 15, balF i X Y Z = balF i X' Y' Z') : X = X' ∧ Y = Y' ∧ Z = Z' := by
  have e2 := eq 2 (by decide); have e4 := eq 4 (by decide)
  have e5 := eq 5 (by decide); have e8 := eq 8 (by decide)
  simp [balF, Computation.bal5C, dot] at e2 e4 e5 e8
  have h1 : X = X' := by linarith
  have h2 : Y * Z = Y' * Z' := by linarith
  have h3 : X * Y * Z = X' * Y' * Z' := by linarith
  have h4 : X * Y ^ 3 * Z = X' * Y' ^ 3 * Z' := by linarith
  have hp : 0 < X * Y * Z := by positivity
  have hYe : Y = Y' := by nlinarith [show Y ^ 2 = Y' ^ 2 by nlinarith]
  exact ⟨h1, hYe, by nlinarith⟩

private lemma cat_inj {X Y Z X' Y' Z' : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (_ : 0 < X') (_ : 0 < Y') (hZ' : 0 < Z')
    (eq : ∀ i ∈ Icc 1 15, catF i X Y Z = catF i X' Y' Z') : X = X' ∧ Y = Y' ∧ Z = Z' := by
  have e2 := eq 2 (by decide); have e4 := eq 4 (by decide); have e5 := eq 5 (by decide)
  have e6 := eq 6 (by decide); have e8 := eq 8 (by decide)
  simp [catF, Computation.cat5C, dot] at e2 e4 e5 e6 e8
  have h1 : X = X' := by linarith
  have h2 : Y = Y' := by linarith
  rw [← h1, ← h2] at e5 e6
  have hp : 0 < X * Y ^ 3 := by positivity
  exact ⟨h1, h2, (pow_left_inj₀ hZ.le hZ'.le (by norm_num)).1 (by nlinarith : Z ^ 6 = Z' ^ 6)⟩

private lemma pse_inj {X Y Z X' Y' Z' : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (_ : 0 < X') (_ : 0 < Y') (hZ' : 0 < Z')
    (eq : ∀ i ∈ Icc 1 15, pseF i X Y Z = pseF i X' Y' Z') : X = X' ∧ Y = Y' ∧ Z = Z' := by
  have e2 := eq 2 (by decide); have e4 := eq 4 (by decide)
  have e5 := eq 5 (by decide); have e8 := eq 8 (by decide)
  simp [pseF, Computation.pse5C, dot] at e2 e4 e5 e8
  have h1 : X = X' := by linarith
  have h2 : Y = Y' := by linarith
  rw [← h1, ← h2] at e5 e8
  have hp : 0 < X * Y := by positivity
  exact ⟨h1, h2, (pow_left_inj₀ hZ.le hZ'.le (by norm_num)).1 (by nlinarith : Z ^ 6 = Z' ^ 6)⟩

private def midTrees (x : Fin 5) : Finset (Finset (Finset (Fin 5))) :=
  (powersetCard 2 ({x}ᶜ : Finset (Fin 5))).image fun A => treeOfClusters {A, insert x A}

private lemma midTrees_nonempty (x : Fin 5) : (midTrees x).Nonempty := by fin_cases x <;> decide

private lemma midTrees_eq :
    midTrees 0 = {T5 13, T5 14, T5 15} ∧ midTrees 1 = {T5 4, T5 7, T5 10} ∧
    midTrees 2 = {T5 1, T5 8, T5 11} ∧ midTrees 3 = {T5 2, T5 5, T5 12} ∧
    midTrees 4 = {T5 3, T5 6, T5 9} := by decide +kernel

private lemma midTrees_relabel (g : Equiv.Perm (Fin 5)) (x : Fin 5) :
    midTrees (g x) = (midTrees x).image (relabelFamily g) := by
  ext T; simp only [midTrees, mem_image, mem_powersetCard, subset_compl_iff_disjoint_right, disjoint_singleton_right]
  refine ⟨fun ⟨A, ⟨h1, h2⟩, h3⟩ => ⟨_, ⟨A.map g.symm.toEmbedding, ⟨by simpa [mem_map_equiv] using h1, by rw [card_map, h2]⟩, rfl⟩,
      by rw [← h3, relabelFamily_treeOfClusters, relabelFamily, image_insert, image_singleton, map_insert]; simp [map_map]⟩,
    fun ⟨_, ⟨B, ⟨h1, h2⟩, rfl⟩, h3⟩ => ⟨B.map g.toEmbedding, ⟨by simpa [mem_map_equiv] using h1, by rw [card_map, h2]⟩,
      by rw [← h3, relabelFamily_treeOfClusters, relabelFamily, image_insert, image_singleton, map_insert]; rfl⟩⟩

private noncomputable def minMid (d : Finset (Finset (Fin 5)) → ℝ) (x : Fin 5) : ℝ :=
  (midTrees x).inf' (midTrees_nonempty x) d

private noncomputable def sumMid (d : Finset (Finset (Fin 5)) → ℝ) (x : Fin 5) : ℝ :=
  ∑ T ∈ midTrees x, d T

private noncomputable def mAll (d : Finset (Finset (Fin 5)) → ℝ) : ℝ :=
  univ.inf' univ_nonempty (minMid d)

private lemma minMid_relabel (τ : SpeciesTree (Fin 5)) (g : Equiv.Perm (Fin 5)) (x : Fin 5) :
    minMid ((τ.relabel g).unrootedDist id) (g x) = minMid (τ.unrootedDist id) x := by
  simp only [minMid, midTrees_relabel, inf'_image]
  exact inf'_congr (midTrees_nonempty x) rfl fun T _ => SpeciesTree.unrootedDist_relabel τ g T

private lemma sumMid_relabel (τ : SpeciesTree (Fin 5)) (g : Equiv.Perm (Fin 5)) (x : Fin 5) :
    sumMid ((τ.relabel g).unrootedDist id) (g x) = sumMid (τ.unrootedDist id) x := by
  rw [sumMid, sumMid, midTrees_relabel, sum_image (relabelFamily_injective g).injOn]
  exact sum_congr rfl fun T _ => SpeciesTree.unrootedDist_relabel τ g T

private lemma mAll_relabel (τ : SpeciesTree (Fin 5)) (g : Equiv.Perm (Fin 5)) :
    mAll ((τ.relabel g).unrootedDist id) = mAll (τ.unrootedDist id) :=
  le_antisymm (le_inf' _ _ fun x _ => (inf'_le (minMid ((τ.relabel g).unrootedDist id)) (mem_univ (g x))).trans (minMid_relabel τ g x).le)
    (le_inf' _ _ fun x _ => (inf'_le (minMid (τ.unrootedDist id)) (mem_univ (g.symm x))).trans
      (by rw [← minMid_relabel τ g (g.symm x), Equiv.apply_symm_apply]))

private def sepMid (f : Fin 5 → ℝ) (A : Finset (Fin 5)) : Prop :=
  ∀ y ∈ A, ∀ z ∉ A, f y < f z

private def algTest (d : Finset (Finset (Fin 5)) → ℝ) (A : Finset (Fin 5)) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, minMid d a = minMid d b) ∧
  (3 * (∑ a ∈ A, sumMid d a - ∑ a ∈ A, minMid d a + 6 * mAll d)) ^ 2 *
    (3 * ∑ a ∈ A, minMid d a + 9 * mAll d) < 60 * mAll d

private def rec5 (d : Finset (Finset (Fin 5)) → ℝ) (U : Finset (Finset (Fin 5)))
    (A : Finset (Fin 5)) : Prop :=
  if #A = 2 then A ∈ U ∧ (¬ sepMid (minMid d) Aᶜ ∨ algTest d A) else sepMid (minMid d) A

private lemma sepMid_relabel (τ : SpeciesTree (Fin 5)) (g : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) :
    sepMid (minMid ((τ.relabel g).unrootedDist id)) (A.map g.toEmbedding) ↔ sepMid (minMid (τ.unrootedDist id)) A :=
  ⟨fun h y hy z hz => by simpa [minMid_relabel] using h (g y) (mem_map_equiv.2 (by simpa)) (g z) (by simpa [mem_map_equiv]),
   fun h y hy z hz => by
    have h' := h (g.symm y) (mem_map_equiv.1 hy) (g.symm z) (mt mem_map_equiv.2 hz)
    rwa [← minMid_relabel τ g (g.symm y), ← minMid_relabel τ g (g.symm z), Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'⟩

private lemma rec5_relabel (τ : SpeciesTree (Fin 5)) (g : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) :
    rec5 ((τ.relabel g).unrootedDist id) (unroot (τ.relabel g).clusters) (A.map g.toEmbedding) ↔
      rec5 (τ.unrootedDist id) (unroot τ.clusters) A := by
  unfold rec5; rw [card_map]; split_ifs with h2
  · rw [SpeciesTree.relabel_clusters, unroot_relabelFamily, map_mem_relabelFamily,
      show (A.map g.toEmbedding)ᶜ = Aᶜ.map g.toEmbedding by ext y; simp [mem_map_equiv], sepMid_relabel]
    refine and_congr_right fun _ => or_congr_right ?_
    simp only [algTest, sum_map, Function.Embedding.coeFn_mk, minMid_relabel, sumMid_relabel, mAll_relabel]
    refine and_congr_left fun _ => ?_
    rw [g.symm.forall_congr_left]; simp only [Equiv.symm_symm, mem_map_equiv, Equiv.symm_apply_apply]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [g.symm.forall_congr_left]; simp [minMid_relabel]
  · exact sepMid_relabel τ g A

private lemma minMid_of_F (τ : SpeciesTree (Fin 5)) (F : ℕ → ℝ) (hF : ∀ i ∈ Icc 1 15, u τ i = F i)
    (h0 : F 14 ≤ F 13 ∧ F 14 = F 15) (h1 : F 7 ≤ F 4 ∧ F 7 = F 10)
    (h2 : F 8 ≤ F 1 ∧ F 8 = F 11) (h3 : F 5 ≤ F 2 ∧ F 5 = F 12) (h4 : F 6 ≤ F 3 ∧ F 6 = F 9) :
    let m := minMid (τ.unrootedDist id)
    m 0 = F 14 ∧ m 1 = F 7 ∧ m 2 = F 8 ∧ m 3 = F 5 ∧ m 4 = F 6 := by
  have go {x : Fin 5} {i j k : ℕ} (hm : midTrees x = {T5 i, T5 j, T5 k})
      (hb : i ∈ Icc 1 15 ∧ j ∈ Icc 1 15 ∧ k ∈ Icc 1 15) (h : F j ≤ F i ∧ F j = F k) :
      minMid (τ.unrootedDist id) x = F j := by
    unfold minMid; simp only [hm]; rw [inf'_insert (by simp), inf'_insert (by simp), inf'_singleton]
    change min (u τ i) (min (u τ j) (u τ k)) = F j
    rw [hF i hb.1, hF j hb.2.1, hF k hb.2.2, ← h.2, min_self, min_eq_right h.1]
  exact ⟨go midTrees_eq.1 (by decide) h0, go midTrees_eq.2.1 (by decide) h1,
    go midTrees_eq.2.2.1 (by decide) h2, go midTrees_eq.2.2.2.1 (by decide) h3,
    go midTrees_eq.2.2.2.2 (by decide) h4⟩

private lemma rec5_of_3vals {τ : SpeciesTree (Fin 5)} {H : Finset (Finset (Fin 5))} {S T : Finset (Fin 5)} {m M1 M2 : ℝ}
    (hsub : τ.clusters ⊆ H) (hST : S ⊆ T) (hSn : S.Nonempty) (hTcn : Tᶜ.Nonempty)
    (hEq : S = T → M1 = M2) (h1 : m ≤ M1) (h2 : M1 ≤ M2)
    (hH : ∀ D ∈ H, 3 ≤ #D → #D ≤ 4 → D = S ∨ D = T)
    (hm : m < M1 ↔ S ∈ τ.clusters) (hT : M1 < M2 ↔ S ≠ T ∧ T ∈ τ.clusters)
    (hf : ∀ x, minMid (τ.unrootedDist id) x = if x ∈ S then m else if x ∈ T then M1 else M2)
    (halg : ∀ A, #A = 2 → Aᶜ ∈ τ.clusters → (algTest (τ.unrootedDist id) A ↔ A ∈ τ.clusters))
    {A : Finset (Fin 5)} (hA2 : 2 ≤ #A) (hA4 : #A ≤ 4) :
    rec5 (τ.unrootedDist id) (unroot τ.clusters) A ↔ A ∈ τ.clusters := by
  have hsep B (h3 : 3 ≤ #B) (h4 : #B ≤ 4) : sepMid (minMid (τ.unrootedDist id)) B ↔ B ∈ τ.clusters := by
    have hBn : B.Nonempty := card_pos.1 (by omega)
    have hBcn : Bᶜ.Nonempty := card_pos.1 (by rw [card_compl]; simp; omega)
    have h3v : sepMid (minMid (τ.unrootedDist id)) B ↔ (B = S ∧ m < M1) ∨ (B = T ∧ M1 < M2) := by
      refine ⟨fun hs => ?_, fun h y hy z hz => by
        rcases h with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ <;> (have := hf y; have := hf z; grind [Subset.trans])⟩
      have hBT : B ⊆ T := fun y hy => by_contra fun hyT => by
        obtain ⟨z, hz⟩ := hBcn; have := hs y hy z (mem_compl.1 hz); have := hf y; have := hf z; grind
      have hSB : S ⊆ B := fun z hz => by_contra fun hzB => by
        obtain ⟨y, hy⟩ := hBn; have := hs y hy z hzB; have := hf y; have := hf z; grind
      by_cases hBS : B = S
      · obtain rfl : S = B := hBS.symm; obtain ⟨y, hy⟩ := hSn
        refine .inl ⟨rfl, ?_⟩
        by_cases hSTe : S = T
        · obtain ⟨z, hz⟩ := hTcn; have := hs y hy z (hSTe ▸ mem_compl.1 hz); have := hf y; have := hf z; have := hEq hSTe; grind
        · obtain ⟨z, hzT, hzS⟩ := exists_of_ssubset (hST.ssubset_of_ne hSTe); have := hs y hy z hzS; have := hf y; have := hf z; grind
      · obtain ⟨x, hxB, hxS⟩ := not_subset.1 fun h => hBS (Subset.antisymm h hSB)
        have hTB : T ⊆ B := fun z hzT => by_contra fun hzB => by have := hs x hxB z hzB; have := hf x; have := hf z; grind
        obtain rfl : T = B := Subset.antisymm hTB hBT; obtain ⟨z, hz⟩ := hTcn
        have := hs x hxB z (mem_compl.1 hz); have := hf x; have := hf z; exact .inr ⟨rfl, by grind⟩
    rw [h3v, hm, hT]
    refine ⟨fun h => h.elim (fun ⟨e, hs⟩ => e ▸ hs) (fun ⟨e, _, ht⟩ => e ▸ ht), fun hB => ?_⟩
    rcases hH B (hsub hB) h3 h4 with rfl | rfl
    · exact .inl ⟨rfl, hB⟩
    · by_cases hSTe : S = B; exacts [.inl ⟨hSTe.symm, hSTe ▸ hB⟩, .inr ⟨rfl, hSTe, hB⟩]
  unfold rec5; split_ifs with h2
  · have hAc3 : #Aᶜ = 3 := by rw [card_compl]; simp [h2]
    have hAu : A ≠ univ := fun h => by simp [h] at h2
    have hAcu : Aᶜ ≠ univ := fun h => by simp [h] at hAc3
    rw [hsep Aᶜ (by omega) (by omega), mem_unroot]
    by_cases hAc : Aᶜ ∈ τ.clusters
    · simp [hAc, hAcu, halg A h2 hAc]
    · simp [hAc, hAu]
  · exact hsep A (by omega) hA4

private lemma rec5_sub_bal (τ : SpeciesTree (Fin 5)) (hsub : τ.clusters ⊆ balanced5)
    (A : Finset (Fin 5)) (hA2 : 2 ≤ #A) (hA4 : #A ≤ 4) :
    rec5 (τ.unrootedDist id) (unroot τ.clusters) A ↔ A ∈ τ.clusters := by
  set X := eVal τ {0, 1}; set Y := eVal τ {0, 1, 2}; set Z := eVal τ {3, 4}
  have hu i (hi : i ∈ Icc 1 15) : u τ i = balF i X Y Z := u_sub_bal τ hsub hi
  have hX0 := eVal_pos τ {0, 1}; have hY0 := eVal_pos τ {0, 1, 2}; have hZ0 := eVal_pos τ {3, 4}
  have hX1 := eVal_le_one τ {0, 1} (by decide); have hY1 := eVal_le_one τ {0, 1, 2} (by decide); have hZ1 := eVal_le_one τ {3, 4} (by decide)
  obtain ⟨hi13, hi1, hi2, hleM, hltM⟩ :
      balF 14 X Y Z ≤ balF 13 X Y Z ∧ balF 8 X Y Z ≤ balF 1 X Y Z ∧ balF 5 X Y Z ≤ balF 2 X Y Z ∧
      balF 14 X Y Z ≤ balF 5 X Y Z ∧ (balF 14 X Y Z < balF 5 X Y Z ↔ Y < 1) := by
    simp [balF, Computation.bal5C, dot]
    have hYZ1 : Y * Z ≤ 1 := by nlinarith
    have hXYZ : 0 < X * Y * Z := by positivity
    exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hYZ1)],
      by nlinarith [mul_pos hY0 hZ0], by nlinarith [mul_nonneg hXYZ.le (show 0 ≤ 1 - Y ^ 2 by nlinarith)],
      ⟨fun h => lt_of_le_of_ne hY1 fun e => by rw [e] at h; linarith,
       fun h => by nlinarith [mul_pos hXYZ (show 0 < 1 - Y ^ 2 by nlinarith)]⟩⟩
  obtain ⟨m0, m1, m2, m3, m4⟩ := minMid_of_F τ _ hu ⟨hi13, rfl⟩ ⟨hi13, rfl⟩ ⟨hi1, rfl⟩ ⟨hi2, rfl⟩ ⟨hi2, rfl⟩
  refine rec5_of_3vals hsub Subset.rfl (by decide) (by decide) (fun _ => rfl) hleM le_rfl (by decide)
    (hltM.trans (eVal_lt_one_iff τ _ (by decide))) (by simp)
    (fun x => by fin_cases x <;> simp [m0, m1, m2, m3, m4] <;> rfl) (fun B h2 hBc => ?_) hA2 hA4
  have hB34 : B = {3, 4} := compl_inj_iff.1
    (((by decide : ∀ D ∈ balanced5, #D = 3 → D = {0, 1, 2}) Bᶜ (hsub hBc) (by rw [card_compl]; simp [h2])).trans (by decide))
  subst hB34
  have hmAll : mAll (τ.unrootedDist id) = balF 14 X Y Z :=
    le_antisymm ((inf'_le _ (mem_univ 0)).trans m0.le) (le_inf' _ _ fun x _ => by
      fin_cases x <;> dsimp; exacts [m0.ge, m1.ge, m2.ge, hleM.trans m3.ge, hleM.trans m4.ge])
  have hm34 {a} (ha : a ∈ ({3, 4} : Finset (Fin 5))) : minMid (τ.unrootedDist id) a = balF 5 X Y Z :=
    (by simpa using ha : a = 3 ∨ a = 4).elim (· ▸ m3) (· ▸ m4)
  have hu' i (hi : i ∈ Icc 1 15) : τ.unrootedDist id (T5 i) = balF i X Y Z := hu i hi
  rw [algTest, ← eVal_lt_one_iff τ {3, 4} (by decide),
    iff_true_intro (fun a ha b hb => (hm34 ha).trans (hm34 hb).symm), true_and,
    sum_pair (by decide), sum_pair (by decide), m3, m4, hmAll,
    sumMid, sumMid, midTrees_eq.2.2.2.1, midTrees_eq.2.2.2.2,
    sum_insert (by decide +kernel), sum_pair (by decide +kernel),
    sum_insert (by decide +kernel), sum_pair (by decide +kernel),
    hu' 2 (by decide), hu' 5 (by decide), hu' 12 (by decide), hu' 3 (by decide), hu' 6 (by decide), hu' 9 (by decide)]
  simp only [balF, Computation.bal5C, dot]; ring_nf
  exact ⟨fun h => lt_of_le_of_ne hZ1 fun e => by rw [show Z = 1 from e] at h; linarith,
    fun h => by nlinarith [mul_pos (show 0 < X * Y ^ 3 * Z by positivity) (show 0 < 1 - Z ^ 2 by nlinarith)]⟩

private lemma rec5_sub_cat (τ : SpeciesTree (Fin 5)) (hsub : τ.clusters ⊆ caterpillar5)
    (A : Finset (Fin 5)) (hA2 : 2 ≤ #A) (hA4 : #A ≤ 4) :
    rec5 (τ.unrootedDist id) (unroot τ.clusters) A ↔ A ∈ τ.clusters := by
  by_cases hZ : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ τ.clusters
  · set X := eVal τ {0, 1}; set Y := eVal τ {0, 1, 2}; set Z := eVal τ {0, 1, 2, 3}
    have hu i (hi : i ∈ Icc 1 15) : u τ i = catF i X Y Z := u_sub_cat τ hsub hi
    have hX0 := eVal_pos τ {0, 1}; have hY0 := eVal_pos τ {0, 1, 2}; have hZ0 := eVal_pos τ {0, 1, 2, 3}
    have hX1 := eVal_le_one τ {0, 1} (by decide); have hY1 := eVal_le_one τ {0, 1, 2} (by decide)
    obtain ⟨hi13, hi1, hi2, hi3, hleM, h34, hltM⟩ :
        catF 14 X Y Z ≤ catF 13 X Y Z ∧ catF 8 X Y Z ≤ catF 1 X Y Z ∧ catF 5 X Y Z ≤ catF 2 X Y Z ∧
        catF 6 X Y Z ≤ catF 3 X Y Z ∧ catF 14 X Y Z ≤ catF 5 X Y Z ∧ catF 5 X Y Z < catF 6 X Y Z ∧
        (catF 14 X Y Z < catF 5 X Y Z ↔ Y < 1) := by
      simp [catF, Computation.cat5C, dot]
      have hZ6 : Z ^ 6 < 1 := pow_lt_one₀ hZ0.le ((eVal_lt_one_iff τ {0, 1, 2, 3} (by decide)).2 hZ) (by norm_num)
      have hXY : 0 < X * Y := by positivity
      exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hY1)],
        by nlinarith, by nlinarith, by nlinarith [mul_nonneg hXY.le (show 0 ≤ 1 - Y ^ 2 by nlinarith)],
        by nlinarith [mul_pos hX0 (pow_pos hY0 3)],
        ⟨fun h => lt_of_le_of_ne hY1 fun e => by rw [e] at h; linarith,
         fun h => by nlinarith [mul_pos hXY (show 0 < 1 - Y ^ 2 by nlinarith)]⟩⟩
    obtain ⟨m0, m1, m2, m3, m4⟩ := minMid_of_F τ _ hu ⟨hi13, rfl⟩ ⟨hi13, rfl⟩ ⟨hi1, rfl⟩ ⟨hi2, rfl⟩ ⟨hi3, rfl⟩
    refine rec5_of_3vals (T := {0, 1, 2, 3}) hsub (by decide) (by decide) (by decide) (fun h => absurd h (by decide)) hleM h34.le (by decide)
      (hltM.trans (eVal_lt_one_iff τ _ (by decide))) ⟨fun _ => ⟨by decide, hZ⟩, fun _ => h34⟩
      (fun x => by fin_cases x <;> simp [m0, m1, m2, m3, m4] <;> rfl) (fun B h2 hBc => ?_) hA2 hA4
    have hB34 : B = {3, 4} := compl_inj_iff.1
      (((by decide : ∀ D ∈ caterpillar5, #D = 3 → D = {0, 1, 2}) Bᶜ (hsub hBc) (by rw [card_compl]; simp [h2])).trans (by decide))
    subst hB34
    exact ⟨fun ⟨heq, _⟩ => (by linarith [heq 3 (by simp) 4 (by simp), m3, m4, h34] : False).elim,
      fun h => absurd (hsub h) (by decide)⟩
  · exact rec5_sub_bal τ (fun B hB =>
      (by decide : ∀ D ∈ caterpillar5, D ≠ {0, 1, 2, 3} → D ∈ balanced5) B (hsub hB) fun e => hZ (e ▸ hB)) A hA2 hA4

private lemma rec5_sub_pse (τ : SpeciesTree (Fin 5)) (hsub : τ.clusters ⊆ pseudocaterpillar5)
    (A : Finset (Fin 5)) (hA2 : 2 ≤ #A) (hA4 : #A ≤ 4) :
    rec5 (τ.unrootedDist id) (unroot τ.clusters) A ↔ A ∈ τ.clusters := by
  set X := eVal τ {0, 1}; set Y := eVal τ {3, 4}; set Z := eVal τ {0, 1, 3, 4}
  have hu i (hi : i ∈ Icc 1 15) : u τ i = pseF i X Y Z := u_sub_pse τ hsub hi
  have hX0 := eVal_pos τ {0, 1}; have hY0 := eVal_pos τ {3, 4}; have hZ0 := eVal_pos τ {0, 1, 3, 4}
  have hX1 := eVal_le_one τ {0, 1} (by decide); have hY1 := eVal_le_one τ {3, 4} (by decide); have hZ1 := eVal_le_one τ {0, 1, 3, 4} (by decide)
  obtain ⟨hi13, hi1, hi2, hleM, hltM⟩ :
      pseF 14 X Y Z ≤ pseF 13 X Y Z ∧ pseF 8 X Y Z ≤ pseF 1 X Y Z ∧ pseF 5 X Y Z ≤ pseF 2 X Y Z ∧
      pseF 14 X Y Z ≤ pseF 8 X Y Z ∧ (pseF 14 X Y Z < pseF 8 X Y Z ↔ Z < 1) := by
    simp [pseF, Computation.pse5C, dot]
    have hZ6 : Z ^ 6 ≤ 1 := pow_le_one₀ hZ0.le hZ1
    exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hY1)],
      by nlinarith, by nlinarith [mul_pos hX0 hY0],
      ⟨fun h => lt_of_le_of_ne hZ1 fun e => by rw [e] at h; linarith,
       fun h => by have := pow_lt_one₀ hZ0.le h (by norm_num : 6 ≠ 0); nlinarith [mul_pos hX0 hY0]⟩⟩
  obtain ⟨m0, m1, m2, m3, m4⟩ := minMid_of_F τ _ hu ⟨hi13, rfl⟩ ⟨hi13, rfl⟩ ⟨hi1, rfl⟩ ⟨hi2, rfl⟩ ⟨hi2, rfl⟩
  exact rec5_of_3vals hsub Subset.rfl (by decide) (by decide) (fun _ => rfl) hleM le_rfl (by decide)
    (hltM.trans (eVal_lt_one_iff τ _ (by decide))) (by simp)
    (fun x => by fin_cases x <;> simp [m0, m1, m2, m3, m4] <;> rfl)
    (fun B h2 hBc => absurd (by rw [card_compl]; simp [h2] : #Bᶜ = 3) ((by decide : ∀ D ∈ pseudocaterpillar5, #D ≠ 3) Bᶜ (hsub hBc)))
    hA2 hA4

private lemma rec5_eq_iff (τ : SpeciesTree (Fin 5)) (A : Finset (Fin 5)) (hA2 : 2 ≤ #A) (hA4 : #A ≤ 4) :
    rec5 (τ.unrootedDist id) (unroot τ.clusters) A ↔ A ∈ τ.clusters := by
  obtain ⟨g, hsub⟩ := n5_exists_sub τ
  rw [← rec5_relabel τ g A, ← map_mem_relabelFamily (e := g), ← SpeciesTree.relabel_clusters]
  have h2 : 2 ≤ #(A.map g.toEmbedding) := by rwa [card_map]
  have h4 : #(A.map g.toEmbedding) ≤ 4 := by rwa [card_map]
  rcases hsub with hs | hs | hs
  exacts [rec5_sub_bal _ hs _ h2 h4, rec5_sub_cat _ hs _ h2 h4, rec5_sub_pse _ hs _ h2 h4]

theorem appC_sameRootedMetricTree {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 5) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameRootedMetricTree σ' := by
  have hU := sameUnrootedMetricTree_of_unrootedDist_eq σ σ' h
  let e : X ≃ Fin 5 := Fintype.equivFinOfCardEq hX
  rw [← SpeciesTree.sameRootedMetricTree_relabel_iff σ σ' e]
  set τ := σ.relabel e; set τ' := σ'.relabel e
  have hd : τ.unrootedDist id = τ'.unrootedDist id := (SpeciesTree.unrootedDist_relabel_eq_iff σ σ' e).2 h
  have hU' : unroot τ.clusters = unroot τ'.clusters := by
    simp only [τ, τ', SpeciesTree.relabel_clusters, unroot_relabelFamily, hU.1]
  have hC : τ.clusters = τ'.clusters := by
    ext A; have hle : #A ≤ 5 := by simpa using card_le_univ A
    by_cases hA : 2 ≤ #A ∧ #A ≤ 4
    · rw [← rec5_eq_iff τ A hA.1 hA.2, ← rec5_eq_iff τ' A hA.1 hA.2, hd, hU']
    · obtain h0 | h1 | h5 : #A = 0 ∨ #A = 1 ∨ #A = 5 := by omega
      · rw [card_eq_zero.1 h0]
        exact ⟨fun h => absurd rfl (τ.nonempty_of_mem ∅ h).ne_empty, fun h => absurd rfl (τ'.nonempty_of_mem ∅ h).ne_empty⟩
      · obtain ⟨x, rfl⟩ := card_eq_one.1 h1; exact ⟨fun _ => τ'.singleton_mem x, fun _ => τ.singleton_mem x⟩
      · rw [eq_univ_of_card A (by simpa using h5)]; exact ⟨fun _ => τ'.univ_mem, fun _ => τ.univ_mem⟩
  obtain ⟨g, hsub⟩ := n5_exists_sub τ
  rw [← SpeciesTree.sameRootedMetricTree_relabel_iff τ τ' g]
  have hCg : (τ.relabel g).clusters = (τ'.relabel g).clusters := by simp [SpeciesTree.relabel_clusters, hC]
  have hu i : u (τ.relabel g) i = u (τ'.relabel g) i :=
    congrFun ((SpeciesTree.unrootedDist_relabel_eq_iff τ τ' g).2 hd) (T5 i)
  have go {H : Finset (Finset (Fin 5))} {A B C : Finset (Fin 5)} {F : ℕ → ℝ → ℝ → ℝ → ℝ} (hs : (τ.relabel g).clusters ⊆ H)
      (hint : ∀ D ∈ H, 2 ≤ #D → D ≠ univ → D = A ∨ D = B ∨ D = C)
      (huF : ∀ υ : SpeciesTree (Fin 5), υ.clusters ⊆ H → ∀ i ∈ Icc 1 15, u υ i = F i (eVal υ A) (eVal υ B) (eVal υ C))
      (hinj : ∀ {X Y Z X' Y' Z'}, 0 < X → 0 < Y → 0 < Z → 0 < X' → 0 < Y' → 0 < Z' →
        (∀ i ∈ Icc 1 15, F i X Y Z = F i X' Y' Z') → X = X' ∧ Y = Y' ∧ Z = Z') :
      (τ.relabel g).SameRootedMetricTree (τ'.relabel g) := by
    obtain ⟨h1, h2, h3⟩ := hinj (eVal_pos _ _) (eVal_pos _ _) (eVal_pos _ _) (eVal_pos _ _) (eVal_pos _ _) (eVal_pos _ _)
      fun i hi => (huF _ hs i hi).symm.trans ((hu i).trans (huF _ (hCg ▸ hs) i hi))
    refine ⟨hCg, fun D hD h2D hDu => ?_⟩
    have eqL {E} (hE : E ∈ (τ.relabel g).clusters) (he : eVal (τ.relabel g) E = eVal (τ'.relabel g) E) :
        (τ.relabel g).length E = (τ'.relabel g).length E := by
      rw [eVal, ite_eq_left hE, eVal, ite_eq_left (hCg ▸ hE), exp_eq_exp, neg_inj] at he; exact he
    rcases hint D (hs hD) h2D hDu with rfl | rfl | rfl <;> [exact eqL hD h1; exact eqL hD h2; exact eqL hD h3]
  rcases hsub with hs | hs | hs
  exacts [go hs (by decide) (fun υ h _ hi => u_sub_bal υ h hi) bal_inj,
    go hs (by decide) (fun υ h _ hi => u_sub_cat υ h hi) cat_inj,
    go hs (by decide) (fun υ h _ hi => u_sub_pse υ h hi) pse_inj]

end ADR11
