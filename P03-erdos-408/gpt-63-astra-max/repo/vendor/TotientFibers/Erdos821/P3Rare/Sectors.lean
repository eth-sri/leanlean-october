module

public import Erdos821.P3Rare.Base

/-! Final assembly of the rare-transfer estimate `MemoryRareTask`
(source §2, `lem:memory-rare`): the promotion sector is sparse in source
omissions and the store-only sector is sparse in target omissions; each is
bounded by contextwise weighted Schur, and the context constants sum to the
pattern mass times a `J`-independent power of `L(x)`. -/

@[expose] public noncomputable section

namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable

section
variable {α Ω κ : Type*} [Fintype Ω] [Fintype κ] (mass w : α → ℝ) (keep : α → Prop)
  (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop) (R C : κ → ℝ) (B : ℕ) (hm : ∀ a, 0 ≤ mass a)
  (hw : ∀ a, 0 < w a) (hK : ∀ j ω a b, 0 ≤ K j ω a b) (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
  (hD : 0 < (Fintype.card Ω : ℝ)) (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
  (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
include hm hw hK hR hC hD hrow hcol

/-- Projected sparse-row context Schur bound; the zero-support hypothesis is
only required on retained sources. -/
theorem normBound_sum_projected_contexts_sparseRows'
    (hbad : ∀ j a, (Finset.univ.filter (keep a ∧ bad j a ·)).card ≤ B)
    (hzero : ∀ j a ω, keep a → ¬ bad j a ω → ∀ b, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω,
          (if keep a ∧ keep b then K j ω a b else 0) : ℝ) : ℂ))
      <| ∑ j, Real.sqrt (R j * ((B : ℝ) / (Fintype.card Ω : ℝ)) * C j) := by
  classical
  let K' := fun j ω a b =>
    if keep a ∧ keep b then K j ω a b else 0
  let bad' := fun j a ω => keep a ∧ bad j a ω
  have hK' : ∀ j ω a b, 0 ≤ K' j ω a b := by
    intro j ω a b
    by_cases h : keep a ∧ keep b <;> simp [K', h, hK]
  have hrow' : ∀ j a ω t, ∑ b ∈ t, K' j ω a b * w b ≤ R j * w a := by
    intro j a ω t
    by_cases ha : keep a
    · simpa [K', ha, Finset.sum_filter] using hrow j a ω <| t.filter keep
    · simpa [K', ha] using mul_nonneg (hR j) (hw a).le
  have hcol' : ∀ j b ω s,
      ∑ a ∈ s, mass a * K' j ω a b * w a ≤ C j * mass b * w b := by
    intro j b ω s
    by_cases hb : keep b
    · simpa [K', hb, Finset.sum_filter] using hcol j b ω <| s.filter keep
    · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) <| hm b) (hw b).le
  have hbadConverted : ∀ j a,
      (@Finset.filter Ω (bad' j a)
        (fun ω => Classical.propDecidable <| bad' j a ω) Finset.univ).card ≤ B := by
    intro j a
    have hf : @Finset.filter Ω (bad' j a)
        (fun ω => Classical.propDecidable <| bad' j a ω) Finset.univ =
        Finset.univ.filter (keep a ∧ bad j a ·) := by
      ext ω
      simp [bad']
    rw [hf]
    exact hbad j a
  have hzero' : ∀ j a ω, ¬ bad' j a ω → ∀ b, K' j ω a b = 0 := by
    intro j a ω hnot b
    by_cases ha : keep a
    · grind
    · simp [K', ha]
  simpa [K'] using normBound_sum_contexts_sparseRows mass w K' bad' R C B
    hm hw hK' hR hC hD hrow' hcol' hbadConverted hzero'

/-- Projected sparse-column context Schur bound; the zero-support hypothesis
is only required on retained targets. -/
theorem normBound_sum_projected_contexts_sparseCols'
    (hbad : ∀ j b, (Finset.univ.filter (keep b ∧ bad j b ·)).card ≤ B)
    (hzero : ∀ j b ω, keep b → ¬ bad j b ω → ∀ a, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω,
          (if keep a ∧ keep b then K j ω a b else 0) : ℝ) : ℂ))
      <| ∑ j, Real.sqrt (R j * (C j * ((B : ℝ) / (Fintype.card Ω : ℝ)))) := by
  classical
  let K' := fun j ω a b =>
    if keep a ∧ keep b then K j ω a b else 0
  let bad' := fun j b ω => keep b ∧ bad j b ω
  have hK' : ∀ j ω a b, 0 ≤ K' j ω a b := by
    intro j ω a b
    by_cases h : keep a ∧ keep b <;> simp [K', h, hK]
  have hrow' : ∀ j a ω t, ∑ b ∈ t, K' j ω a b * w b ≤ R j * w a := by
    intro j a ω t
    by_cases ha : keep a
    · simpa [K', ha, Finset.sum_filter] using hrow j a ω <| t.filter keep
    · simpa [K', ha] using mul_nonneg (hR j) (hw a).le
  have hcol' : ∀ j b ω s,
      ∑ a ∈ s, mass a * K' j ω a b * w a ≤ C j * mass b * w b := by
    intro j b ω s
    by_cases hb : keep b
    · simpa [K', hb, Finset.sum_filter] using hcol j b ω <| s.filter keep
    · simpa [K', hb] using mul_nonneg (mul_nonneg (hC j) <| hm b) (hw b).le
  have hbadConverted : ∀ j b,
      (@Finset.filter Ω (bad' j b)
        (fun ω => Classical.propDecidable <| bad' j b ω) Finset.univ).card ≤ B := by
    intro j b
    have hf : @Finset.filter Ω (bad' j b)
        (fun ω => Classical.propDecidable <| bad' j b ω) Finset.univ =
        Finset.univ.filter (keep b ∧ bad j b ·) := by
      ext ω
      simp [bad']
    rw [hf]
    exact hbad j b
  have hzero' : ∀ j b ω, ¬ bad' j b ω → ∀ a, K' j ω a b = 0 := by
    intro j b ω hnot a
    by_cases hb : keep b
    · grind
    · simp [K', hb]
  simpa [K'] using normBound_sum_contexts_sparseCols mass w K' bad' R C B
    hm hw hK' hR hC hD hrow' hcol' hbadConverted hzero'

end

section
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} (A : Model F P J m)

section
variable (r : MemoryParameters F) (theta : ℝ) (i : Fin n)

section
variable (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
  (s t : P.MemoryState <| J + F.ell)

theorem promotionContextKernel_nonneg :
    0 ≤ promotionContextKernel A r theta i ctx O s t := by
  unfold promotionContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) <| edgeSymmetryFactor_nonneg P _
  positivity

theorem storeOnlyContextKernel_nonneg :
    0 ≤ storeOnlyContextKernel A r theta i ctx O s t := by
  unfold storeOnlyContextKernel
  apply mul_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) <| edgeSymmetryFactor_nonneg P _
  positivity

end

variable (keep : P.MemoryState (J + F.ell) → Prop) (mass w : P.MemoryState (J + F.ell) → ℝ)
  (R C : EdgeTransferContext A → ℝ) (B : ℕ) (hm : ∀ s, 0 ≤ mass s) (hw : ∀ s, 0 < w s)
  (hD : 0 < (Fintype.card <| OmissionChoices P (J + F.ell) F.ell : ℝ)) (hR : ∀ ctx, 0 ≤ R ctx)
  (hC : ∀ ctx, 0 ≤ C ctx)
include hm hw hD hR hC

theorem promotionOmissionAverage_projectedNormBound' (hrow : ∀ ctx O s T,
      ∑ t ∈ T, promotionContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * promotionContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx s,
      (Finset.univ.filter (keep s ∧ promotionContextBadOmission A i ctx s ·)).card ≤ B) :
    NormBound mass
      (projectKernel keep fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ))
      <| ∑ ctx : EdgeTransferContext A,
        Real.sqrt (R ctx * ((B : ℝ) /
          (Fintype.card <| OmissionChoices P (J + F.ell) F.ell : ℝ)) * C ctx) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K := fun ctx O s t =>
    promotionContextKernel A r theta i ctx O s t
  let bad :=
    fun ctx s O => promotionContextBadOmission A i ctx s O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    intro ctx O s t
    exact promotionContextKernel_nonneg A r theta i ctx O s t
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx s,
      (Finset.univ.filter (keep s ∧ bad ctx s ·)).card ≤ B := by
    intro ctx s
    simpa [bad] using hbad ctx s
  have hzero' : ∀ ctx s O, keep s → ¬ bad ctx s O → ∀ t, K ctx O s t = 0 := by
    intro ctx s O _ hnot t
    exact promotionContextKernel_zero_of_not_bad A r theta i ctx O s t hnot
  have hbase := normBound_sum_projected_contexts_sparseRows' mass w keep K bad R C B
    hm hw hK' hR hC hD hrow' hcol' hbad' hzero'
  have hEq (s t : P.MemoryState <| J + F.ell) :
      projectKernel keep (fun s t =>
        (promotionOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          (if keep s ∧ keep t then K ctx O s t else 0) : ℝ) : ℂ) := by
    by_cases hs : keep s <;> by_cases ht : keep t
    · simp only [projectKernel, hs, ht, and_self, ite_true]
      rw [promotionOmissionAverageKernel_context_sum]
      simp [K, Ω, Finset.mul_sum]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
    · simp [projectKernel, hs, ht, K]
  intro S T f g
  simpa only [hEq] using hbase S T f g

theorem storeOnlyOmissionAverage_projectedNormBound' (hrow : ∀ ctx O s T,
      ∑ t ∈ T, storeOnlyContextKernel A r theta i ctx O s t * w t ≤ R ctx * w s)
    (hcol : ∀ ctx O t S,
      ∑ s ∈ S, mass s * storeOnlyContextKernel A r theta i ctx O s t * w s ≤
        C ctx * mass t * w t)
    (hbad : ∀ ctx t,
      (Finset.univ.filter (keep t ∧ storeOnlyContextBadOmission A i ctx t ·)).card ≤ B) :
    NormBound mass
      (projectKernel keep fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ))
      <| ∑ ctx : EdgeTransferContext A,
        Real.sqrt (R ctx * (C ctx * ((B : ℝ) /
          (Fintype.card <| OmissionChoices P (J + F.ell) F.ell : ℝ)))) := by
  classical
  let Ω := OmissionChoices P (J + F.ell) F.ell
  let K := fun ctx O s t =>
    storeOnlyContextKernel A r theta i ctx O s t
  let bad :=
    fun ctx t O => storeOnlyContextBadOmission A i ctx t O
  have hK' : ∀ ctx O s t, 0 ≤ K ctx O s t := by
    intro ctx O s t
    exact storeOnlyContextKernel_nonneg A r theta i ctx O s t
  have hrow' : ∀ ctx s O T, ∑ t ∈ T, K ctx O s t * w t ≤ R ctx * w s := by
    intro ctx s O T
    simpa [K] using hrow ctx O s T
  have hcol' : ∀ ctx t O S,
      ∑ s ∈ S, mass s * K ctx O s t * w s ≤ C ctx * mass t * w t := by
    intro ctx t O S
    simpa [K] using hcol ctx O t S
  have hbad' : ∀ ctx t,
      (Finset.univ.filter (keep t ∧ bad ctx t ·)).card ≤ B := by
    intro ctx t
    simpa [bad] using hbad ctx t
  have hzero' : ∀ ctx t O, keep t → ¬ bad ctx t O → ∀ s, K ctx O s t = 0 := by
    intro ctx t O _ hnot s
    exact storeOnlyContextKernel_zero_of_not_bad A r theta i ctx O s t hnot
  have hbase := normBound_sum_projected_contexts_sparseCols' mass w keep K bad R C B
    hm hw hK' hR hC hD hrow' hcol' hbad' hzero'
  have hEq (s t : P.MemoryState <| J + F.ell) :
      projectKernel keep (fun s t =>
        (storeOnlyOmissionAverageKernel A r.rho theta i s t : ℂ)) s t =
      ∑ ctx : EdgeTransferContext A,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ O : Ω,
          (if keep s ∧ keep t then K ctx O s t else 0) : ℝ) : ℂ) := by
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

/-- Projected dirty edge kernel from projected sector bounds. -/
theorem normBound_projected_dirty_of_sectorBounds (rho theta : ℝ)
    (i : Fin n) (phi : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1)
    (mass : P.MemoryState (J + F.ell) → ℝ) (keep : P.MemoryState (J + F.ell) → Prop)
    (c₁ c₂ : ℝ) (hmass : ∀ s, 0 ≤ mass s)
    (hprom : NormBound mass
      (projectKernel keep fun s t => (promotionOmissionAverageKernel A rho theta i s t : ℂ)) c₁)
    (hstore : NormBound mass
      (projectKernel keep fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ)) c₂) :
    NormBound mass (projectKernel keep <| memoryEdgeKernel A n rho theta i .dirty phi)
      <| c₁ + c₂ := by
  classical
  let K₁ := fun s t =>
    if keep s ∧ keep t then promotionOmissionAverageKernel A rho theta i s t else 0
  let K₂ := fun s t =>
    if keep s ∧ keep t then storeOnlyOmissionAverageKernel A rho theta i s t else 0
  have e₁ : (fun s t => ((K₁ s t : ℝ) : ℂ)) =
      projectKernel keep (fun s t => (promotionOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₁, projectKernel]
    split_ifs <;> simp
  have e₂ : (fun s t => ((K₂ s t : ℝ) : ℂ)) =
      projectKernel keep (fun s t => (storeOnlyOmissionAverageKernel A rho theta i s t : ℂ)) := by
    funext s t
    simp only [K₂, projectKernel]
    split_ifs <;> simp
  apply normBound_of_two_positive_dominations mass _ K₁ K₂ c₁ c₂ hmass
  · intro s t
    simp only [K₁]
    split_ifs
    · apply promotionOmissionAverageKernel_nonneg
    · exact le_rfl
  · intro s t
    simp only [K₂]
    split_ifs
    · apply storeOnlyOmissionAverageKernel_nonneg
    · exact le_rfl
  · intro s t
    simp only [K₁, K₂, projectKernel]
    split_ifs
    · exact memoryEdgeKernel_dirty_omission_domination A rho theta i phi hphi s t
    · simp
  · rw [e₁]
    exact hprom
  · rw [e₂]
    exact hstore

end

theorem normBound_mono' {α : Type*} {mass : α → ℝ} {K : α → α → ℂ} {c c' : ℝ}
    (h : NormBound mass K c) (hc : c ≤ c') : NormBound mass K c' := by
  intro S T f g
  refine le_trans (h S T f g) ?_
  gcongr

end Erdos821.P3Rare
