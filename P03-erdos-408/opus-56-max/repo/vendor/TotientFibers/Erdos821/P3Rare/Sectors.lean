module

public import Erdos821.P3Rare.Base
public import Erdos821.P3Edge.LargeX
public import Erdos821.P3Edge.Polylog
public import Erdos821.P3Edge.PromoBound
public import Erdos821.P3Edge.SmallFresh

/-! Final assembly of the rare-transfer estimate `MemoryRareTask`
(source §2, `lem:memory-rare`): the promotion sector is sparse in source
omissions and the store-only sector is sparse in target omissions; each is
bounded by contextwise weighted Schur, and the context constants sum to the
pattern mass times a `J`-independent power of `L(x)`. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Rare

open Erdos821.Blueprint.Graph Erdos821.S2Core

section
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} (A : Model F P J m)

section
variable (r : MemoryParameters F) (theta : ℝ) (i : Fin n)

section
variable (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell) (s t : P.MemoryState (J + F.ell))

theorem promotionContextKernel_nonneg :
    0 ≤ promotionContextKernel A r theta i ctx O s t := by
  unfold promotionContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  positivity

theorem storeOnlyContextKernel_nonneg :
    0 ≤ storeOnlyContextKernel A r theta i ctx O s t := by
  unfold storeOnlyContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  positivity

end

section
variable (keep : P.MemoryState (J + F.ell) → Prop) (mass w : P.MemoryState (J + F.ell) → ℝ) (R C : EdgeTransferContext A → ℝ) (B : ℕ) (hm : ∀ s, 0 ≤ mass s) (hw : ∀ s, 0 < w s) (hD : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)) (hR : ∀ ctx, 0 ≤ R ctx) (hC : ∀ ctx, 0 ≤ C ctx)
include hm hw hD hR hC

theorem promotionOmissionAverage_projectedNormBound'
    (hrow : ∀ ctx O s T,
      ∑ t ∈ T, promotionContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * promotionContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx s,
      (Finset.univ.filter (fun O => keep s ∧ promotionContextBadOmission A i ctx s O)).card ≤ B) :
    NormBound mass
      (projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t)))
      (∑ ctx : EdgeTransferContext A,
        Real.sqrt (R ctx * (B /
          Fintype.card (OmissionChoices P (J + F.ell) F.ell)) * C ctx)) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K : EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) →
      P.MemoryState (J + F.ell) → ℝ := fun ctx O s t =>
    promotionContextKernel A r theta i ctx O s t
  let bad : EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop :=
    fun ctx s O => promotionContextBadOmission A i ctx s O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    grind [promotionContextKernel_nonneg]
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx s,
      (Finset.univ.filter (fun O : Ω => keep s ∧ bad ctx s O)).card ≤ B := by
    intro ctx s
    simpa [bad] using hbad ctx s
  have hzero' : ∀ ctx s O, keep s → ¬ bad ctx s O → ∀ t, K ctx O s t = 0 := by
    intro ctx s O _ hnot t
    exact show promotionContextKernel A r theta i ctx O s t = 0 by
        classical
        unfold promotionContextKernel
        have hsum :
            (∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ tr : TransferChoice s,
                  let c : EdgeChoice A s :=
                    (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
                  if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
                    ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro πS hπS
          apply Finset.sum_eq_zero
          intro τ hτ
          apply Finset.sum_eq_zero
          intro tr htr
          let c : EdgeChoice A s :=
            (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
          by_cases hp : edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c
          · obtain ⟨idx, hW⟩ := show ∃ idx : OldMemoryIndex s, PromotionWitness A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1 s (fun g => c.1 g.val) idx (omissionOfPerm P J F.ell c.1) by
              classical
              obtain ⟨g, hne⟩ := hp.2
              obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
              let j' : {j : Fin (J + F.ell) // j ∈ c.2.2.2.2.2.1 g} := ⟨j, hj⟩
              let idx : OldMemoryIndex s := ⟨g, c.2.2.2.2.2.2 g j'⟩
              refine ⟨idx, c.1, permuteActive c.2.1 t, c.2.2.2.2, ?_, ?_, ?_⟩
              · intro h
                rfl
              · simpa [edgeChoiceValid] using hp.1.1
              grind
            have hO : omissionOfPerm P J F.ell c.1 = O := by
              rw [omissionOfPerm_combinePermutations]
              exact πS.property
            rw [show (fun g => c.1 g.val) = ctx.2.2 by
                funext g
                dsimp [c]
                simp [combinePermutations, g.property]] at hW
            exact False.elim (hnot ⟨idx, by grind⟩)
          grind
        grind
  have hbase := show NormBound mass (fun a b => ∑ j, (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if keep a ∧ keep b then K j ω a b else 0 : ℝ) : ℂ)) (∑ j, Real.sqrt (R j * ((B : ℝ) / (Fintype.card Ω : ℝ)) * C j)) by
      classical
      let K' : Erdos821.P3Rare.EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun j ω a b =>
        if keep a ∧ keep b then K j ω a b else 0
      let bad' : Erdos821.P3Rare.EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop := fun j a ω => keep a ∧ bad j a ω
      simpa [K'] using normBound_sum_contexts_sparseRows mass w K' bad' R C B
        hm hw (by grind) hR hC hD (by
            intro j a ω t
            by_cases ha : keep a
            · simpa [K', ha, Finset.sum_filter] using hrow' j a ω (t.filter keep)
            · simpa [K', ha] using mul_nonneg (hR j) (hw a).le) (by
            intro j b ω s
            by_cases hb : keep b
            · simpa [K', hb, Finset.sum_filter] using hcol' j b ω (s.filter keep)
            · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le) (by
                intro j a
                rw [show @Finset.filter Ω (bad' j a) (fun ω => Classical.propDecidable (bad' j a ω)) Finset.univ = Finset.univ.filter (fun ω => keep a ∧ bad j a ω) by grind]
                exact hbad' j a) (by grind)
  have hEq (s t : P.MemoryState (J + F.ell)) :
      projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          if keep s ∧ keep t then K ctx O s t else 0 : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [promotionOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g

theorem storeOnlyOmissionAverage_projectedNormBound'
    (hrow : ∀ ctx O s T,
      ∑ t ∈ T, storeOnlyContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * storeOnlyContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx t,
      (Finset.univ.filter (fun O => keep t ∧ storeOnlyContextBadOmission A i ctx t O)).card ≤ B) :
    NormBound mass
      (projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t)))
      (∑ ctx : EdgeTransferContext A,
        Real.sqrt (R ctx * (C ctx * (B /
          Fintype.card (OmissionChoices P (J + F.ell) F.ell))))) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K : EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) →
      P.MemoryState (J + F.ell) → ℝ := fun ctx O s t =>
    storeOnlyContextKernel A r theta i ctx O s t
  let bad : EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop :=
    fun ctx t O => storeOnlyContextBadOmission A i ctx t O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    grind [storeOnlyContextKernel_nonneg]
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx t,
      (Finset.univ.filter (fun O : Ω => keep t ∧ bad ctx t O)).card ≤ B := by
    intro ctx t
    simpa [bad] using hbad ctx t
  have hzero' : ∀ ctx t O, keep t → ¬ bad ctx t O → ∀ s, K ctx O s t = 0 := by
    intro ctx t O _ hnot s
    exact show storeOnlyContextKernel A r theta i ctx O s t = 0 by
        classical
        unfold storeOnlyContextKernel
        have hsum :
            (∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ tr : TransferChoice s,
                  let c : EdgeChoice A s :=
                    (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
                  if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                    ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro π hπ
          apply Finset.sum_eq_zero
          intro τS hτS
          apply Finset.sum_eq_zero
          intro tr htr
          let c : EdgeChoice A s :=
            (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
          by_cases hp : edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c
          · have hBig : (fun g => c.2.1 g.val) = ctx.2.2 := by
              funext g
              dsimp [c]
              simp [combinePermutations, g.property]
            exact False.elim (hnot (by
                refine ⟨s, c, rfl, rfl, ?_, hp.1, ?_, ?_⟩
                · grind
                · rcases hp.2 with ⟨hstore, _⟩
                  simpa [edgeHasStore] using hstore
                · exact (show omissionOfPerm P J F.ell c.2.1 = O by
                    rw [omissionOfPerm_combinePermutations]
                    exact τS.property).symm))
          grind
        grind
  have hbase := show NormBound mass (fun a b => ∑ j, (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if keep a ∧ keep b then K j ω a b else 0 : ℝ) : ℂ)) (∑ j, Real.sqrt (R j * (C j * ((B : ℝ) / (Fintype.card Ω : ℝ))))) by
      classical
      let K' : Erdos821.P3Rare.EdgeTransferContext A → Ω → P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun j ω a b =>
        if keep a ∧ keep b then K j ω a b else 0
      let bad' : Erdos821.P3Rare.EdgeTransferContext A → P.MemoryState (J + F.ell) → Ω → Prop := fun j b ω => keep b ∧ bad j b ω
      simpa [K'] using normBound_sum_contexts_sparseCols mass w K' bad' R C B
        hm hw (by grind) hR hC hD (by
            intro j a ω t
            by_cases ha : keep a
            · simpa [K', ha, Finset.sum_filter] using hrow' j a ω (t.filter keep)
            · simpa [K', ha] using mul_nonneg (hR j) (hw a).le) (by
            intro j b ω s
            by_cases hb : keep b
            · simpa [K', hb, Finset.sum_filter] using hcol' j b ω (s.filter keep)
            · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le) (by
                intro j b
                rw [show @Finset.filter Ω (bad' j b) (fun ω => Classical.propDecidable (bad' j b ω)) Finset.univ = Finset.univ.filter (fun ω => keep b ∧ bad j b ω) by grind]
                exact hbad' j b) (by grind)
  have hEq (s t : P.MemoryState (J + F.ell)) :
      projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          if keep s ∧ keep t then K ctx O s t else 0 : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [storeOnlyOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g

end

end

/-- Projected dirty edge kernel from projected sector bounds. -/
theorem normBound_projected_dirty_of_sectorBounds (rho theta)
    (i) (phi)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1)
    (mass) (keep)
    (c₁ c₂) (hmass : ∀ s, 0 ≤ mass s)
    (hprom : NormBound mass
      (projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t))) c₁)
    (hstore : NormBound mass
      (projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t))) c₂) :
    NormBound mass (projectKernel keep (memoryEdgeKernel A n rho theta i .dirty phi))
      (c₁ + c₂) := by
  classical
  let K₁ : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun s t =>
    if keep s ∧ keep t then promotionOmissionAverageKernel A rho theta i s t else 0
  let K₂ : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℝ := fun s t =>
    if keep s ∧ keep t then storeOnlyOmissionAverageKernel A rho theta i s t else 0
  have e₁ : (fun s t => (K₁ s t : ℂ)) =
      projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t)) := by
    funext s t
    simp only [K₁, projectKernel]
    split_ifs <;> simp
  have e₂ : (fun s t => (K₂ s t : ℂ)) =
      projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₂, projectKernel]
    split_ifs <;> simp
  apply normBound_of_two_positive_dominations mass _ K₁ K₂ c₁ c₂ hmass
  · intro s t
    simp only [K₁]
    split_ifs
    · unfold promotionOmissionAverageKernel
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        grind [omissionRestrictedAbsoluteKernel_nonneg]
    · exact le_rfl
  · intro s t
    simp only [K₂]
    split_ifs
    · unfold storeOnlyOmissionAverageKernel
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        grind [omissionRestrictedAbsoluteKernel_nonneg]
    · exact le_rfl
  · intro s t
    simp only [K₁, K₂, projectKernel]
    split_ifs
    · simpa [promotionOmissionAverageKernel, storeOnlyOmissionAverageKernel] using
        show ‖memoryEdgeKernel A n rho theta i .dirty phi s t‖ ≤ (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ * ∑ O : OmissionChoices P (J + F.ell) F.ell, omissionRestrictedAbsoluteKernel A n rho theta i .dirty true O (fun _ _ c => edgeHasPromotion c) s t + (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ * ∑ O : OmissionChoices P (J + F.ell) F.ell, omissionRestrictedAbsoluteKernel A n rho theta i .dirty false O (fun _ _ c => edgeHasStoreOnly c) s t by
            calc
              _ ≤ _ :=
                memoryEdgeKernel_norm_le A n rho theta i .dirty phi hphi s t
              _ = _ := by
                  have hprom := omissionRestrictedAbsoluteKernel_average A rho theta i .dirty true
                    (fun _ _ c => edgeHasPromotion c) s t
                  have hstore := omissionRestrictedAbsoluteKernel_average A rho theta i .dirty false
                    (fun _ _ c => edgeHasStoreOnly c) s t
                  grind [absoluteMemoryEdgeKernel_dirty_split]
    · simp
  · grind
  grind

end

theorem normBound_mono' {α : Type*} {mass : α → ℝ} {K } {c c' }
    (h : NormBound mass K c) (hc : c ≤ c') : NormBound mass K c' := by
  intro S T f g
  refine le_trans (h S T f g) ?_
  gcongr
