module

public import ADR11.MSC.Basic

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]

def relabelFamily (e : X ≃ Y) (F : Finset (Finset X)) : Finset (Finset Y) :=
  F.image fun A => A.map e.toEmbedding

private lemma map_compl (e : X ≃ Y) (A : Finset X) : (A.map e.toEmbedding)ᶜ = Aᶜ.map e.toEmbedding := by
  ext y; simp [mem_map_equiv]

omit [DecidableEq X] [DecidableEq Y] in
private lemma map_eq_univ_iff (e : X ≃ Y) (A : Finset X) : A.map e.toEmbedding = univ ↔ A = univ := by
  rw [← map_univ_equiv e, map_inj]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem relabelFamily_injective (e : X ≃ Y) : Function.Injective (relabelFamily e) :=
  image_injective (map_injective e.toEmbedding)

omit [Fintype X] [Fintype Y] in
theorem relabelFamily_symm (e : X ≃ Y) (F : Finset (Finset X)) :
    relabelFamily e.symm (relabelFamily e F) = F := by
  ext A; simp [relabelFamily, map_map]

theorem unroot_relabelFamily (e : X ≃ Y) (F : Finset (Finset X)) :
    unroot (relabelFamily e F) = relabelFamily e (unroot F) := by
  unfold unroot relabelFamily
  rw [← map_univ_equiv e, ← image_erase (map_injective e.toEmbedding), image_union, image_image, image_image]
  congr 2; funext A; exact map_compl e A

def relabelFamilyEquiv (e : X ≃ Y) : Finset (Finset X) ≃ Finset (Finset Y) where
  toFun := relabelFamily e
  invFun := relabelFamily e.symm
  left_inv := relabelFamily_symm e
  right_inv := fun F => by simpa using relabelFamily_symm e.symm F

omit [Fintype X] [DecidableEq X] [Fintype Y] in
theorem map_mem_relabelFamily {e : X ≃ Y} {F : Finset (Finset X)} {A : Finset X} :
    A.map e.toEmbedding ∈ relabelFamily e F ↔ A ∈ F := by
  simp [relabelFamily, map_inj]

section Kernels

variable {L : Type*} [Fintype L] [DecidableEq L] {M : Type*} [Fintype M] [DecidableEq M]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem kingmanGenerator_relabel (e : L ≃ M) (F G : Finset (Finset L)) :
    kingmanGenerator (relabelFamily e F) (relabelFamily e G) = kingmanGenerator F G := by
  have hroots : roots (relabelFamily e F) = relabelFamily e (roots F) := by
    unfold roots relabelFamily; rw [filter_image]; congr 1
    exact filter_congr fun A _ => by simp only [forall_mem_image, map_subset_map, map_inj]
  unfold kingmanGenerator; rw [hroots, show #(relabelFamily e (roots F)) = #(roots F) from card_image_of_injective _ (map_injective e.toEmbedding)]
  rcases eq_or_ne G F with rfl | hGF
  · simp
  · rw [ite_eq_right fun h => hGF (relabelFamily_injective e h), ite_eq_right hGF]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨A', hA', B', hB', hAB', hF⟩
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'; obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
      exact ⟨A, hA, B, hB, fun h => hAB' (h ▸ rfl), relabelFamily_injective e (by rw [hF]; unfold relabelFamily; rw [image_insert, map_union])⟩
    · rintro ⟨A, hA, B, hB, hAB, rfl⟩
      exact ⟨A.map e.toEmbedding, mem_image_of_mem _ hA, B.map e.toEmbedding, mem_image_of_mem _ hB,
        fun h => hAB (map_injective _ h), by unfold relabelFamily; rw [image_insert, map_union]⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem kingmanTransition_relabel (e : L ≃ M) (t : ℝ) (F G : Finset (Finset L)) :
    kingmanTransition t (relabelFamily e F) (relabelFamily e G) = kingmanTransition t F G := by
  let π := relabelFamilyEquiv e
  have hQ : (t • kingmanGenerator (L := M)).submatrix π π = t • kingmanGenerator (L := L) := by
    ext F G; simp [Matrix.submatrix_apply, π, relabelFamilyEquiv, kingmanGenerator_relabel]
  have hpow (k : ℕ) : ((t • kingmanGenerator (L := M)).submatrix π π) ^ k = ((t • kingmanGenerator (L := M)) ^ k).submatrix π π := by
    induction k with | zero => simp [Matrix.submatrix_one_equiv] | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, pow_succ]
  exact (hasSum_exp_apply (t • kingmanGenerator (L := M)) (π F) (π G)).unique
    ((hasSum_exp_apply (t • kingmanGenerator (L := L)) F G).congr_fun fun k => by rw [← hQ, hpow k]; rfl)

private theorem forestDist_relabel (e : X ≃ Y) (eL : L ≃ M) (H : Finset (Finset X))
    {len : Finset X → ℝ} {len' : Finset Y → ℝ} (hlen : ∀ A, len' (A.map e.toEmbedding) = len A)
    {s : L → X} {s' : M → Y} (hs : ∀ l, s' (eL l) = e (s l)) (A : Finset X) (G : Finset (Finset L)) :
    forestDist (relabelFamily e H) len' s' (A.map e.toEmbedding) (relabelFamily eL G) =
      forestDist H len s A G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [forestDist.eq_1 (relabelFamily e H), forestDist.eq_1 H]
  have hch : childClusters (relabelFamily e H) (A.map e.toEmbedding) = relabelFamily e (childClusters H A) := by
    unfold childClusters relabelFamily; rw [filter_image]; congr 1
    exact filter_congr fun _ _ => by simp only [map_ssubset_map, forall_mem_image]
  let ψ : childClusters H A ≃ childClusters (relabelFamily e H) (A.map e.toEmbedding) :=
    (Equiv.finsetCongr e).subtypeEquiv fun B => by rw [hch, Equiv.finsetCongr_apply, map_mem_relabelFamily]
  let Φ := ψ.arrowCongr (relabelFamilyEquiv eL)
  rw [← Φ.sum_comp]; refine sum_congr rfl fun f _ => ?_
  have hΦ (B : childClusters H A) : Φ f (ψ B) = relabelFamily eL (f B) := by simp [Φ, Equiv.arrowCongr_apply, relabelFamilyEquiv]
  congr 1
  · rw [← ψ.prod_comp]; exact prod_congr rfl fun B _ => by rw [hΦ]; exact ih B (mem_childClusters.1 B.2).2.1 (f B)
  · have hsup : univ.sup (Φ f) = relabelFamily eL (univ.sup f) := by
      rw [apply_sup_eq_sup_comp (relabelFamily eL) (fun _ _ => image_union _ _) (image_empty _)]
      conv_lhs => rw [← map_univ_equiv ψ, sup_map]
      exact sup_congr rfl fun B _ => hΦ B
    have hsf : sampledForest s' (A.map e.toEmbedding) = relabelFamily eL (sampledForest s A) := by
      ext C; simp only [mem_sampledForest, relabelFamily, mem_image]
      refine ⟨fun ⟨l', hl', hC⟩ => ⟨{eL.symm l'}, ⟨eL.symm l', by
          have := hs (eL.symm l'); rw [eL.apply_symm_apply] at this; rwa [this, mem_map_equiv, e.symm_apply_apply] at hl', rfl⟩,
          by rw [← hC]; simp⟩,
        fun ⟨_, ⟨l, hl, h1⟩, h2⟩ => ⟨eL l, by rw [hs]; exact mem_map_of_mem _ hl, by rw [← h2, ← h1]; simp⟩⟩
    rw [hsup, hsf, show relabelFamily eL (univ.sup f) ∪ relabelFamily eL (sampledForest s A) =
        relabelFamily eL (univ.sup f ∪ sampledForest s A) from (image_union _ _).symm]
    simp only [populationKernel, map_eq_univ_iff]; split_ifs
    · unfold kingmanAbsorption; simp_rw [kingmanTransition_relabel]
    · rw [hlen]; exact kingmanTransition_relabel eL _ _ G

end Kernels

def SpeciesTree.relabel (σ : SpeciesTree X) (e : X ≃ Y) : SpeciesTree Y where
  clusters := relabelFamily e σ.clusters
  univ_mem := mem_image.2 ⟨univ, σ.univ_mem, map_univ_equiv e⟩
  singleton_mem y := mem_image.2 ⟨{e.symm y}, σ.singleton_mem _, by simp⟩
  nonempty_of_mem B hB := let ⟨A, hA, eA⟩ := mem_image.1 hB; eA ▸ map_nonempty.2 (σ.nonempty_of_mem A hA)
  laminar B hB C hC := by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB; obtain ⟨A', hA', rfl⟩ := mem_image.1 hC
    rw [map_subset_map, map_subset_map, disjoint_map]; exact σ.laminar A hA A' hA'
  length B := σ.length (B.map e.symm.toEmbedding)
  length_pos B hB hBu := by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB; simp only [map_map, Function.Embedding.equiv_toEmbedding_trans_symm_toEmbedding, map_refl]
    exact σ.length_pos A hA fun h => hBu ((map_eq_univ_iff e A).2 h)

@[simp] theorem SpeciesTree.relabel_clusters (σ : SpeciesTree X) (e : X ≃ Y) :
    (σ.relabel e).clusters = relabelFamily e σ.clusters := rfl

@[simp] theorem SpeciesTree.relabel_length_map (σ : SpeciesTree X) (e : X ≃ Y) (A : Finset X) :
    (σ.relabel e).length (A.map e.toEmbedding) = σ.length A := by
  show σ.length ((A.map e.toEmbedding).map e.symm.toEmbedding) = _; rw [map_map]; simp

private lemma isBinary_relabel {σ : SpeciesTree X} (e : X ≃ Y) (h : σ.IsBinary) :
    (σ.relabel e).IsBinary := fun C hC hC2 => by
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hC; rw [card_map] at hC2
  obtain ⟨P, hP, Q, hQ, hPQ, hPQD⟩ := h D hD hC2
  exact ⟨P.map e.toEmbedding, mem_image_of_mem _ hP, Q.map e.toEmbedding, mem_image_of_mem _ hQ,
    (disjoint_map _).2 hPQ, by rw [← map_union, hPQD]⟩

theorem SpeciesTree.isBinary_relabel_iff (σ : SpeciesTree X) (e : X ≃ Y) :
    (σ.relabel e).IsBinary ↔ σ.IsBinary := by
  refine ⟨fun h => ?_, isBinary_relabel e⟩
  have h1 := isBinary_relabel e.symm h
  have h2 : (σ.relabel e).relabel e.symm = σ := by
    cases σ; simp [SpeciesTree.relabel, relabelFamily_symm, map_map]
  rwa [h2] at h1

theorem SpeciesTree.unrootedDist_relabel (σ : SpeciesTree X) (e : X ≃ Y) (T : Finset (Finset X)) :
    (σ.relabel e).unrootedDist id (relabelFamily e T) = σ.unrootedDist id T := by
  have hr G : (σ.relabel e).rootedDist id (relabelFamily e G) = σ.rootedDist id G := by
    unfold SpeciesTree.rootedDist
    simpa [map_univ_equiv] using forestDist_relabel e e σ.clusters (σ.relabel_length_map e) (s := id) (s' := id) (fun _ => rfl) univ G
  unfold SpeciesTree.unrootedDist; rw [← (relabelFamilyEquiv e).sum_comp]
  exact sum_congr rfl fun G _ => by
    simp only [relabelFamilyEquiv, Equiv.coe_fn_mk, unroot_relabelFamily, (relabelFamily_injective e).eq_iff, hr]

theorem SpeciesTree.unrootedDist_relabel_eq_iff (σ σ' : SpeciesTree X) (e : X ≃ Y) :
    (σ.relabel e).unrootedDist id = (σ'.relabel e).unrootedDist id ↔ σ.unrootedDist id = σ'.unrootedDist id :=
  ⟨fun h => funext fun T => by simpa [unrootedDist_relabel] using congrFun h (relabelFamily e T),
   fun h => funext fun T => let ⟨T₀, hT⟩ := (relabelFamilyEquiv e).surjective T
     by rw [← hT]; simp only [relabelFamilyEquiv, Equiv.coe_fn_mk, unrootedDist_relabel, h]⟩

theorem SpeciesTree.sameRootedMetricTree_relabel_iff (σ σ' : SpeciesTree X) (e : X ≃ Y) :
    (σ.relabel e).SameRootedMetricTree (σ'.relabel e) ↔ σ.SameRootedMetricTree σ' := by
  unfold SpeciesTree.SameRootedMetricTree
  refine and_congr (relabelFamily_injective e).eq_iff ⟨fun h A hA hA2 hAu => ?_, fun h B hB hB2 hBu => ?_⟩
  · simpa [relabel_length_map] using h (A.map e.toEmbedding) (map_mem_relabelFamily.2 hA) (by rwa [card_map])
      fun h' => hAu ((map_eq_univ_iff e A).1 h')
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    simpa [relabel_length_map] using h A hA (by rwa [card_map] at hB2) fun h' => hBu ((map_eq_univ_iff e A).2 h')

theorem SpeciesTree.unrootedLength_relabel (σ : SpeciesTree X) (e : X ≃ Y) (A : Finset X) :
    (σ.relabel e).unrootedLength (A.map e.toEmbedding) = σ.unrootedLength A := by
  unfold SpeciesTree.unrootedLength; rw [relabel_clusters]; unfold relabelFamily
  rw [filter_image, sum_image fun _ _ _ _ h => map_injective _ h]
  exact sum_congr (filter_congr fun _ _ => by simp only [ne_eq, map_eq_univ_iff, map_inj, map_compl])
    fun C _ => relabel_length_map σ e C

theorem SpeciesTree.sameUnrootedMetricTree_relabel_iff (σ σ' : SpeciesTree X) (e : X ≃ Y) :
    (σ.relabel e).SameUnrootedMetricTree (σ'.relabel e) ↔ σ.SameUnrootedMetricTree σ' := by
  unfold SpeciesTree.SameUnrootedMetricTree; simp only [relabel_clusters, unroot_relabelFamily]
  refine and_congr (relabelFamily_injective e).eq_iff ⟨fun h A hA hA2 hAc2 => ?_, fun h B hB hB2 hBc2 => ?_⟩
  · simpa [unrootedLength_relabel] using h (A.map e.toEmbedding) (map_mem_relabelFamily.2 hA)
      (by rwa [card_map]) (by rwa [map_compl, card_map])
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    simpa [unrootedLength_relabel] using h A hA (by rwa [card_map] at hB2) (by rwa [map_compl, card_map] at hBc2)

end ADR11
