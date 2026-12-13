module

public import ADR11.Nonbinary
public import ADR11.Identifiability.Quartets
public import ADR11.MSC.Marginal

@[expose] public section

namespace ADR11

open Finset Real

private abbrev q4 (B : Finset (Fin 4)) : Finset (Finset (Fin 4)) := treeOfClusters {B}
private def Q4 : Finset (Finset (Finset (Fin 4))) := {q4 {0, 1}, q4 {0, 2}, q4 {0, 3}}

private lemma unrootedLength_eq_zero_of_notMem {σ : SpeciesTree (Fin 4)} {C : Finset (Fin 4)}
    (hC : C ∉ unroot σ.clusters) : σ.unrootedLength C = 0 :=
  sum_eq_zero fun D hD => by
    obtain ⟨a, b, rfl | rfl⟩ := mem_filter.1 hD
    exacts [absurd (mem_unroot.2 (.inl ⟨a, b⟩)) hC, absurd (mem_unroot.2 (.inr ⟨a, b⟩)) hC]

private lemma n4_formula (σ : SpeciesTree (Fin 4)) :
    ∃ L ≥ 0,
      (∀ {B : Finset (Fin 4)}, #B = 2 →
        σ.unrootedDist id (q4 B) = 1 / 3 * exp (-L) + (1 - exp (-σ.unrootedLength B)) ∧
        (B ∈ unroot σ.clusters → σ.unrootedLength B = L)) ∧
      ((∀ B : Finset (Fin 4), #B = 2 → B ∉ unroot σ.clusters) → L = 0) ∧
      (∀ T ∉ Q4, σ.unrootedDist id T = 0) := by
  obtain ⟨g, hsub⟩ := n4_exists_sub σ
  set τ := σ.relabel g
  have hL : τ.unrootedLength {0, 1} =
      (if ({0, 1} : Finset (Fin 4)) ∈ τ.clusters then τ.length {0, 1} else 0) +
      (if ({2, 3} : Finset (Fin 4)) ∈ τ.clusters then τ.length {2, 3} else 0) := by
    rw [SpeciesTree.unrootedLength, show τ.clusters.filter (fun C => C ≠ univ ∧ (C = {0, 1} ∨ C = ({0, 1} : Finset (Fin 4))ᶜ)) =
        ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).filter (· ∈ τ.clusters) by
          have : ({0, 1} : Finset (Fin 4)) ≠ univ ∧ ({2, 3} : Finset (Fin 4)) ≠ univ ∧ ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
          ext C; simp only [mem_filter, mem_insert, mem_singleton]; grind,
      sum_filter, sum_pair (by decide)]
  have go {H} (hs : τ.clusters ⊆ H) (hH : IsHierarchy H) (f : (Finset (Fin 4) → ℝ) → ℝ)
      (h4 : ∀ υ : SpeciesTree (Fin 4), υ.clusters = H →
        υ.unrootedDist id (q4 {0, 1}) = 1 - 2 / 3 * exp (-f υ.length) ∧
        υ.unrootedDist id (q4 {0, 2}) = 1 / 3 * exp (-f υ.length) ∧
        υ.unrootedDist id (q4 {0, 3}) = 1 / 3 * exp (-f υ.length))
      (hc : Continuous fun ε : ℝ => exp (-f fun A => if A ∈ τ.clusters then τ.length A else ε))
      (hfeq : τ.unrootedLength {0, 1} = f fun A => if A ∈ τ.clusters then τ.length A else 0) :
      τ.unrootedDist id (q4 {0, 1}) = 1 - 2 / 3 * exp (-τ.unrootedLength {0, 1}) ∧
      τ.unrootedDist id (q4 {0, 2}) = 1 / 3 * exp (-τ.unrootedLength {0, 1}) ∧
      τ.unrootedDist id (q4 {0, 3}) = 1 / 3 * exp (-τ.unrootedLength {0, 1}) := by
    rw [hfeq]; exact ⟨lim_unrootedDist_eq τ hH hs _ (fun ℓ => 1 - 2 / 3 * exp (-f ℓ)) (fun υ hυ => (h4 υ hυ).1)
        (continuous_const.sub (continuous_const.mul hc)).continuousAt,
      lim_unrootedDist_eq τ hH hs _ (fun ℓ => 1 / 3 * exp (-f ℓ)) (fun υ hυ => (h4 υ hυ).2.1)
        (continuous_const.mul hc).continuousAt,
      lim_unrootedDist_eq τ hH hs _ (fun ℓ => 1 / 3 * exp (-f ℓ)) (fun υ hυ => (h4 υ hυ).2.2)
        (continuous_const.mul hc).continuousAt⟩
  obtain ⟨h1, h2, h3⟩ := hsub.elim
    (fun hb => go hb ⟨by decide, by decide, by decide, by decide⟩ (fun ℓ => ℓ {0, 1} + ℓ {2, 3})
      fourTaxa_balanced ((lim_continuous_length τ {0, 1}).add (lim_continuous_length τ {2, 3})).neg.rexp hL)
    (fun hc => go hc ⟨by decide, by decide, by decide, by decide⟩ (fun ℓ => ℓ {0, 1}) fourTaxa_caterpillar
      (lim_continuous_length τ {0, 1}).neg.rexp
      (by rw [hL, ite_eq_right fun h : ({2, 3} : Finset (Fin 4)) ∈ τ.clusters => absurd (hc h) (by decide), add_zero]))
  have h23 : τ.unrootedLength {2, 3} = τ.unrootedLength {0, 1} := by
    rw [show ({2, 3} : Finset (Fin 4)) = ({0, 1} : Finset (Fin 4))ᶜ by decide, SpeciesTree.unrootedLength_compl]
  refine ⟨τ.unrootedLength {0, 1}, sum_nonneg fun D hD => (τ.length_pos D (mem_filter.1 hD).1 (mem_filter.1 hD).2.1).le,
    fun {B} hB2 => ?_, fun hall => unrootedLength_eq_zero_of_notMem fun hm =>
      hall (({0, 1} : Finset (Fin 4)).map g.symm.toEmbedding) (by simp) (by
        rw [← map_mem_relabelFamily (e := g), ← unroot_relabelFamily]; simpa [map_map, τ] using hm),
    fun T hT => ?_⟩
  · rw [← SpeciesTree.unrootedDist_relabel σ g (q4 B), q4, relabelFamily_treeOfClusters,
      relabelFamily, image_singleton, ← SpeciesTree.unrootedLength_relabel σ g B]
    set B' := B.map g.toEmbedding
    have hB'2 : #B' = 2 := by rw [card_map, hB2]
    change τ.unrootedDist id (q4 B') = 1 / 3 * exp (-τ.unrootedLength {0, 1}) + (1 - exp (-τ.unrootedLength B')) ∧
      (B ∈ unroot σ.clusters → τ.unrootedLength B' = τ.unrootedLength {0, 1})
    by_cases h12 : B' = {0, 1} ∨ B' = {2, 3}
    · rw [show q4 B' = q4 {0, 1} from h12.elim (· ▸ rfl) (· ▸ by decide +kernel),
        show τ.unrootedLength B' = τ.unrootedLength {0, 1} from h12.elim (· ▸ rfl) (· ▸ h23), h1]
      exact ⟨by ring, fun _ => rfl⟩
    · have hn : B' ∉ unroot τ.clusters := fun hm =>
        have hU : unroot τ.clusters ⊆ unroot balanced4 := fun D hD =>
          have go' {H} (hs : τ.clusters ⊆ H) : D ∈ unroot H :=
            mem_unroot.2 ((mem_unroot.1 hD).imp (fun ⟨a, b⟩ => ⟨hs a, b⟩) (fun ⟨a, b⟩ => ⟨hs a, b⟩))
          hsub.elim go' fun hc => (by decide : unroot caterpillar4 = unroot balanced4) ▸ go' hc
        h12 ((by decide : ∀ D ∈ unroot balanced4, #D = 2 → D = {0, 1} ∨ D = {2, 3}) B' (hU hm) hB'2)
      have hd : τ.unrootedDist id (q4 B') = 1 / 3 * exp (-τ.unrootedLength {0, 1}) := by
        rcases (by decide +kernel : ∀ C : Finset (Fin 4), #C = 2 → ¬(C = {0, 1} ∨ C = {2, 3}) →
            q4 C = q4 {0, 2} ∨ q4 C = q4 {0, 3}) B' hB'2 h12 with ht | ht <;> [rw [ht, h2]; rw [ht, h3]]
      rw [hd, unrootedLength_eq_zero_of_notMem hn]
      exact ⟨by simp, fun hm => absurd (by rwa [SpeciesTree.relabel_clusters, unroot_relabelFamily, map_mem_relabelFamily]) hn⟩
  · have hrest : ∑ U ∈ univ \ Q4, τ.unrootedDist id U = 0 := by
      have := unrootedDist_sum τ id; rw [← sum_sdiff (subset_univ Q4)] at this
      have hsum : ∑ U ∈ Q4, τ.unrootedDist id U = 1 := by
        rw [Q4, sum_insert (by decide +kernel), sum_pair (by decide +kernel)]; linarith
      linarith
    have hQ4 : Q4 = (univ.filter fun B : Finset (Fin 4) => #B = 2).image q4 := by decide +kernel
    rw [← SpeciesTree.unrootedDist_relabel σ g T]
    exact (sum_eq_zero_iff_of_nonneg fun U _ => unrootedDist_nonneg τ id U).1 hrest _
      (mem_sdiff.2 ⟨mem_univ _, fun hmem => hT (hQ4 ▸ by
        obtain ⟨C, hC, hEq⟩ := mem_image.1 (hQ4 ▸ hmem)
        refine mem_image.2 ⟨C.map g.symm.toEmbedding, mem_filter.2 ⟨mem_univ _, by rw [card_map, (mem_filter.1 hC).2]⟩, ?_⟩
        have := congrArg (relabelFamily g.symm) hEq
        rwa [relabelFamily_symm, relabelFamily_treeOfClusters, relabelFamily, image_singleton] at this)⟩)

theorem unrootedDist_eq_iff_four {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) :
    σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' := by
  let e : X ≃ Fin 4 := Fintype.equivFinOfCardEq hX
  rw [← SpeciesTree.unrootedDist_relabel_eq_iff σ σ' e, ← SpeciesTree.sameUnrootedMetricTree_relabel_iff σ σ' e]
  generalize σ.relabel e = s; generalize σ'.relabel e = s'
  obtain ⟨L, hLnn, hs, hL0, hQ⟩ := n4_formula s
  obtain ⟨L', hL'nn, hs', hL'0, hQ'⟩ := n4_formula s'
  have hlt {τ : SpeciesTree (Fin 4)} {M : ℝ} (hM : 0 ≤ M)
      (hf : ∀ {B : Finset (Fin 4)}, #B = 2 →
        τ.unrootedDist id (q4 B) = 1 / 3 * exp (-M) + (1 - exp (-τ.unrootedLength B)) ∧
        (B ∈ unroot τ.clusters → τ.unrootedLength B = M))
      {B : Finset (Fin 4)} (hB2 : #B = 2) :
      B ∈ unroot τ.clusters ↔ 1 / 3 < τ.unrootedDist id (q4 B) := by
    rw [(hf hB2).1]; by_cases hB : B ∈ unroot τ.clusters
    · have hpos : 0 < τ.unrootedLength B :=
        sum_pos (fun D hD => τ.length_pos D (mem_filter.1 hD).1 (mem_filter.1 hD).2.1)
          ((mem_unroot.1 hB).elim (fun ⟨a, b⟩ => ⟨B, mem_filter.2 ⟨a, b, .inl rfl⟩⟩)
            fun ⟨a, b⟩ => ⟨Bᶜ, mem_filter.2 ⟨a, b, .inr rfl⟩⟩)
      rw [← (hf hB2).2 hB]; exact iff_of_true hB (by linarith [exp_lt_one_iff.2 (neg_lt_zero.2 hpos)])
    · rw [unrootedLength_eq_zero_of_notMem hB]; simp only [neg_zero, exp_zero, sub_self, add_zero]
      exact iff_of_false hB (by linarith [exp_le_one_iff.2 (neg_nonpos.2 hM)])
  refine ⟨fun h => ⟨?_, fun A hA h2 h2' => ?_⟩, fun ⟨hU, hL⟩ => ?_⟩
  · ext A; by_cases hA2 : #A = 2
    · rw [hlt hLnn hs hA2, hlt hL'nn hs' hA2, h]
    · have hne (τ : SpeciesTree (Fin 4)) : A ∈ unroot τ.clusters ↔ #A = 1 ∨ #A = 3 := by
        have hAc : #Aᶜ = 4 - #A := by rw [card_compl]; simp
        have hle : #A ≤ 4 := by simpa using card_le_univ A
        refine ⟨fun h => ?_, fun h => by
          rcases h with h1 | h3
          · obtain ⟨x, rfl⟩ := card_eq_one.1 h1; exact mem_unroot.2 (.inl ⟨τ.singleton_mem x, by fin_cases x <;> decide⟩)
          · obtain ⟨x, hx⟩ := card_eq_one.1 (show #Aᶜ = 1 by omega); exact mem_unroot.2 (.inr ⟨hx ▸ τ.singleton_mem x, by rw [hx]; fin_cases x <;> decide⟩)⟩
        obtain ⟨h1, h2⟩ := τ.isHierarchy.nonempty_of_mem_unroot h
        have := h1.card_pos; have : #A ≠ 4 := fun e => h2 (eq_univ_of_card A (by simpa using e)); omega
      rw [hne s, hne s']
  · have hA2 : #A = 2 := by have := card_compl A; simp at this; omega
    have hA' : A ∈ unroot s'.clusters := (hlt hL'nn hs' hA2).2 (h ▸ (hlt hLnn hs hA2).1 hA)
    have h1 := congrFun h (q4 A)
    rw [(hs hA2).1, (hs' hA2).1, ← (hs hA2).2 hA, ← (hs' hA2).2 hA'] at h1
    exact neg_inj.1 (exp_eq_exp.1 (by linarith))
  · have hLeq {B : Finset (Fin 4)} (hB2 : #B = 2) : s.unrootedLength B = s'.unrootedLength B := by
      by_cases hB : B ∈ unroot s.clusters
      · exact hL B hB (by omega) (by rw [card_compl, hB2]; simp)
      · rw [unrootedLength_eq_zero_of_notMem hB, unrootedLength_eq_zero_of_notMem (hU ▸ hB)]
    have hLM : L = L' := by
      by_cases hex : ∃ B : Finset (Fin 4), #B = 2 ∧ B ∈ unroot s.clusters
      · obtain ⟨B, hB2, hB⟩ := hex; rw [← (hs hB2).2 hB, ← (hs' hB2).2 (hU ▸ hB), hLeq hB2]
      · push Not at hex; rw [hL0 hex, hL'0 fun B hB2 => hU ▸ hex B hB2]
    funext T; by_cases hT : T ∈ Q4
    · rcases (by simpa [Q4] using hT : T = q4 {0, 1} ∨ T = q4 {0, 2} ∨ T = q4 {0, 3}) with rfl | rfl | rfl <;>
        rw [(hs (by decide)).1, (hs' (by decide)).1, hLM, hLeq (by decide)]
    · rw [hQ T hT, hQ' T hT]

theorem sameUnrootedMetricTree_of_unrootedDist_eq {X : Type*} [Fintype X] [DecidableEq X]
    (σ σ' : SpeciesTree X) (h : σ.unrootedDist id = σ'.unrootedDist id) :
    σ.SameUnrootedMetricTree σ' :=
  SpeciesTree.sameUnrootedMetricTree_of_restrict σ σ' fun Q hQ hQ4 =>
    (unrootedDist_eq_iff_four (by simpa using hQ4) _ _).1 (unrootedDist_restrict_eq h Q hQ)

end ADR11
