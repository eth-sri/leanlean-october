module

public import ADR11.MSC.Basic

@[expose] public section

namespace ADR11

open Finset

private abbrev Fs (α : Type*) := Finset (Finset α)

section Sums

variable {ι : Type*} [DecidableEq ι] {L : Type*} [Fintype L] [DecidableEq L]

private noncomputable def csum (T : Finset ι) (φ : ι → Fs L → ℝ) (w : Fs L → ℝ) : ℝ :=
  ∑ f : T → Fs L, (∏ B : T, φ B (f B)) * w (univ.sup f)

private theorem csum_congr {T : Finset ι} {φ φ' : ι → Fs L → ℝ} {w w' : Fs L → ℝ}
    (hφ : ∀ B ∈ T, φ B = φ' B) (hw : ∀ F, w F = w' F) : csum T φ w = csum T φ' w' :=
  sum_congr rfl fun _ _ => by rw [hw]; congr 1; exact prod_congr rfl fun B _ => by rw [hφ B B.2]

private theorem csum_union {T₁ T₂ : Finset ι} (h : Disjoint T₁ T₂) (φ : ι → Fs L → ℝ) (w : Fs L → ℝ) :
    csum (T₁ ∪ T₂) φ w = csum T₁ φ (fun F₁ => csum T₂ φ (fun F₂ => w (F₁ ∪ F₂))) := by
  unfold csum
  rw [← (Equiv.piFinsetUnion (fun _ : ι => Fs L) h).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun f₁ _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun f₂ _ => ?_
  set g := Equiv.piFinsetUnion (fun _ : ι => Fs L) h (f₁, f₂)
  have hl B (hB : B ∈ T₁) : g ⟨B, mem_union_left _ hB⟩ = f₁ ⟨B, hB⟩ := Equiv.piFinsetUnion_left _ h hB _
  have hr B (hB : B ∈ T₂) : g ⟨B, mem_union_right _ hB⟩ = f₂ ⟨B, hB⟩ := Equiv.piFinsetUnion_right _ h hB _
  have hprod : ∏ B : ↥(T₁ ∪ T₂), φ B (g B) = (∏ B : T₁, φ B (f₁ B)) * ∏ B : T₂, φ B (f₂ B) := by
    rw [← (Equiv.Finset.union T₁ T₂ h).prod_comp, Fintype.prod_sum_type]
    congr 1
    · exact prod_congr rfl fun B _ => by rw [Equiv.Finset.union_inl, hl B B.2]
    · exact prod_congr rfl fun B _ => by rw [Equiv.Finset.union_inr, hr B B.2]
  have hsup : univ.sup g = univ.sup f₁ ∪ univ.sup f₂ := by
    ext C; simp only [mem_union, mem_sup, mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨B, hB, hC⟩ => hB.imp (fun h1 => ⟨B, h1, by rwa [← hl B h1]⟩) (fun h2 => ⟨B, h2, by rwa [← hr B h2]⟩),
      fun h => h.elim (fun ⟨B, h1, hC⟩ => ⟨B, .inl h1, by rwa [hl B h1]⟩) (fun ⟨B, h2, hC⟩ => ⟨B, .inr h2, by rwa [hr B h2]⟩)⟩
  rw [hprod, hsup, mul_assoc]

end Sums

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

private theorem forestDist_erase_of_len_eq_zero {H : Fs X} (hH : IsHierarchy H)
    {len : Finset X → ℝ} {D : Finset X} (hDu : D ≠ univ) (hlen : len D = 0) (s : L → X)
    (A : Finset X) (G : Fs L) : forestDist (H.erase D) len s A G = forestDist H len s A G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  have hfe H' A' G' : forestDist H' len s A' G' = csum (childClusters H' A') (forestDist H' len s)
      (fun F => populationKernel len A' (F ∪ sampledForest s A') G') := by rw [forestDist]; rfl
  rw [hfe, hfe]
  refine (csum_congr (fun B hB => funext fun G => ih B (mem_childClusters.1 hB).2.1 G) fun _ => rfl).trans ?_
  by_cases hD : D ∈ childClusters H A
  · obtain ⟨hDH, hDA, hDmax⟩ := mem_childClusters.1 hD
    have hch : childClusters (H.erase D) A = childClusters H D ∪ (childClusters H A).erase D := by
      ext E; rw [mem_union, mem_erase, mem_childClusters, mem_childClusters, mem_childClusters]
      refine ⟨fun ⟨hE, hEA, hmax⟩ => ?_, fun h => ?_⟩
      · obtain ⟨hED, hEH⟩ := mem_erase.1 hE
        by_cases hc : ∃ C ∈ H, E ⊂ C ∧ C ⊂ A
        · obtain ⟨C, hC, hEC, hCA⟩ := hc
          have hCD : C = D := by_contra fun hne => hmax C (mem_erase.2 ⟨hne, hC⟩) hEC hCA
          exact .inl ⟨hEH, hCD ▸ hEC, fun C' hC' h1 h2 => hmax C' (mem_erase.2 ⟨ne_of_ssubset h2, hC'⟩) h1 (h2.trans hDA)⟩
        · exact .inr ⟨hED, hEH, hEA, fun C hC hEC hCA => hc ⟨C, hC, hEC, hCA⟩⟩
      · rcases h with ⟨hEH, hED, hmax⟩ | ⟨hED, hEH, hEA, hmax⟩
        · refine ⟨mem_erase.2 ⟨ne_of_ssubset hED, hEH⟩, hED.trans hDA, fun C hC hEC hCA => ?_⟩
          obtain ⟨hCD, hCH⟩ := mem_erase.1 hC; obtain ⟨e, he⟩ := hH.2.2.1 E hEH
          rcases hH.2.2.2 C hCH D hDH with h | h | h
          · exact hmax C hCH hEC (lt_of_le_of_ne h hCD)
          · exact hDmax C hCH (lt_of_le_of_ne h (Ne.symm hCD)) hCA
          · exact disjoint_left.1 h (hEC.subset he) (hED.subset he)
        · exact ⟨mem_erase.2 ⟨hED, hEH⟩, hEA, fun C hC => hmax C (mem_of_mem_erase hC)⟩
    have hdisj : Disjoint (childClusters H D) ((childClusters H A).erase D) :=
      disjoint_left.2 fun E hE hE' => (mem_childClusters.1 (mem_of_mem_erase hE')).2.2 D hDH (mem_childClusters.1 hE).2.1 hDA
    have hφD x : forestDist H len s D x = csum (childClusters H D) (forestDist H len s)
        (fun F => if F ∪ sampledForest s D = x then 1 else 0) := by
      rw [hfe H D x]; exact csum_congr (fun _ _ => rfl) fun F => by
        simp [populationKernel, hDu, hlen, kingmanTransition_zero, Matrix.one_apply]
    have hsf : sampledForest s D ⊆ sampledForest s A := fun C hC =>
      let ⟨l, hl, e⟩ := mem_sampledForest.1 hC; mem_sampledForest.2 ⟨l, hDA.subset hl, e⟩
    rw [hch, csum_union hdisj]
    conv_rhs => rw [show childClusters H A = {D} ∪ (childClusters H A).erase D by rw [← insert_eq, insert_erase hD],
      csum_union (disjoint_singleton_left.2 (notMem_erase D _))]
    rw [show ∀ w : Fs L → ℝ, csum {D} (forestDist H len s) w = ∑ x, forestDist H len s D x * w x from fun w =>
        Fintype.sum_equiv (Equiv.funUnique ({D} : Fs X) (Fs L)) _ (fun x => forestDist H len s D x * w x)
          fun f => by rw [Fintype.prod_unique, univ_unique, sup_singleton]; rfl]
    simp_rw [hφD]; unfold csum; simp_rw [sum_mul, mul_assoc]; rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← mul_sum]; congr 1; simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun f₂ _ => by congr 2; ext C; have := @hsf C; simp only [mem_union]; tauto
  · rw [show childClusters (H.erase D) A = childClusters H A by
      ext E; rw [mem_childClusters, mem_childClusters]
      refine ⟨fun ⟨hE, hEA, hmax⟩ => ⟨mem_of_mem_erase hE, hEA, fun C hC hEC hCA => ?_⟩,
        fun ⟨hE, hEA, hmax⟩ => ⟨mem_erase.2 ⟨fun e => hD (mem_childClusters.2 ⟨e ▸ hE, e ▸ hEA, e ▸ hmax⟩), hE⟩,
          hEA, fun C hC => hmax C (mem_of_mem_erase hC)⟩⟩
      rcases eq_or_ne C D with rfl | hCD
      · obtain ⟨C', hC', h1, h2⟩ : ∃ C' ∈ H, C ⊂ C' ∧ C' ⊂ A := by_contra fun hno =>
          hD (mem_childClusters.2 ⟨hC, hCA, fun C' hC' h1 h2 => hno ⟨C', hC', h1, h2⟩⟩)
        exact hmax C' (mem_erase.2 ⟨(ne_of_ssubset h1).symm, hC'⟩) (hEC.trans h1) h2
      · exact hmax C (mem_erase.2 ⟨hCD, hC⟩) hEC hCA]

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_forestDist (H : Fs X) {len : ℝ → Finset X → ℝ}
    (hlen : ∀ A, Continuous fun ε => len ε A) (s : L → X) (A : Finset X) (G : Fs L) :
    Continuous fun ε => forestDist H (len ε) s A G := by
  have hkt (F G : Fs L) : Continuous fun t : ℝ => kingmanTransition t F G := by
    open scoped Matrix.Norms.Operator in
    have h : Continuous fun t : ℝ => NormedSpace.exp (t • (kingmanGenerator (L := L))) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (continuous_apply G).comp ((continuous_apply F).comp h)
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [show (fun ε => forestDist H (len ε) s A G) = fun ε =>
      ∑ f : childClusters H A → Fs L, (∏ B : childClusters H A, forestDist H (len ε) s B (f B)) *
        populationKernel (len ε) A (univ.sup f ∪ sampledForest s A) G from funext fun _ => by rw [forestDist]]
  refine continuous_finsetSum _ fun f _ => Continuous.mul
    (continuous_finsetProd _ fun B _ => ih B (mem_childClusters.1 B.2).2.1 (f B)) ?_
  by_cases hA : A = univ <;> simp only [populationKernel, hA, ↓reduceIte]
  · exact continuous_const
  · exact (hkt _ G).comp (hlen A)

theorem SpeciesTree.tendsto_unrootedDistOf (σ : SpeciesTree X) {H : Finset (Finset X)}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) (s : L → X) (T : Finset (Finset L)) :
    Filter.Tendsto (fun ε : ℝ => unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else ε) s T)
      (nhds 0) (nhds (σ.unrootedDist s T)) := by
  have hcont : Continuous fun ε : ℝ => unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else ε) s T :=
    continuous_finsetSum _ fun G _ => continuous_if_const _
      (fun _ => continuous_forestDist H (fun _ => by split_ifs <;> fun_prop) s univ G) fun _ => continuous_const
  have hsub0 : ∀ {H' : Fs X}, IsHierarchy H' → σ.clusters ⊆ H' →
      ∀ {len : Finset X → ℝ}, (∀ D ∈ H', D ∉ σ.clusters → len D = 0) →
      ∀ G, forestDist H' len s univ G = forestDist σ.clusters len s univ G := by
    intro H' hH' hsub' len hlen G
    induction hn : #(H' \ σ.clusters) generalizing H' with
    | zero => rw [Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)) hsub']
    | succ n ih =>
      obtain ⟨D, hD⟩ := card_pos.1 (by omega : 0 < #(H' \ σ.clusters))
      obtain ⟨hDH, hDH₀⟩ := mem_sdiff.1 hD
      have hDu : D ≠ univ := fun e => hDH₀ (e ▸ σ.univ_mem)
      rw [← forestDist_erase_of_len_eq_zero hH' hDu (hlen D hDH hDH₀) s univ G]
      exact ih ⟨mem_erase.2 ⟨hDu.symm, hH'.1⟩, fun x => mem_erase.2 ⟨fun e => hDH₀ (e.symm ▸ σ.singleton_mem x), hH'.2.1 x⟩,
          fun A hA => hH'.2.2.1 A (mem_of_mem_erase hA), fun A hA B hB => hH'.2.2.2 A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)⟩
        (fun B hB => mem_erase.2 ⟨fun e => hDH₀ (e ▸ hB), hsub' hB⟩)
        (fun B hB hB₀ => hlen B (mem_of_mem_erase hB) hB₀)
        (by rw [erase_sdiff_comm, card_erase_of_mem hD, hn, Nat.add_sub_cancel])
  have h0 : unrootedDistOf H (fun A => if A ∈ σ.clusters then σ.length A else (0 : ℝ)) s T = σ.unrootedDist s T := by
    unfold unrootedDistOf SpeciesTree.unrootedDist SpeciesTree.rootedDist
    refine sum_congr rfl fun G _ => ?_; split_ifs; swap; · rfl
    rw [hsub0 hH hsub (fun _ _ hD => ite_eq_right hD) G,
      forestDist_congr_len (fun _ hA _ => ite_eq_left hA) s σ.univ_mem G]
  rw [← h0]; exact hcont.tendsto 0

end ADR11
