module

public import OAI.NumberTheory.DirichletL.Reflection.InactiveRows
public import OAI.NumberTheory.DirichletL.Reflection.MarkedTuples

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CanonicalQuadraticSieve

open scoped Classical

noncomputable section

variable {σ φ : Type*} [Fintype σ] [DecidableEq σ]

theorem supported_inactive_source_energy (rows : Finset (Ideal Eis))
    (L : σ→Finset (Ideal Eis)) (T : Finset σ) (F : φ→Ideal Eis) (H : σ→ℝ)
    (hzero : ∀ i,∀ P∈L i,P≠0) (hH : ∀ i,∀ P∈L i,(Ideal.absNorm P:ℝ)≤H i)
    (w : ∀ i,L i→ℂ) (hw : ∀ i P,‖w i P‖≤1)
    (f : ∀ K : rows,supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val→ℂ)
    (E : ℝ) (hE : 0≤E)
    (hf : ∀ b : ∀ i : {i // i∉T},L i.val,
      ∑ K : inactiveRowSet rows L T F b,
        ‖f ⟨K.val,(Finset.mem_filter.mp K.property).1⟩ ⟨b,(Finset.mem_filter.mp K.property).2⟩‖^2 ≤E) :
    ∑ K : rows,‖∑ b : supportedSlotChoices (fun i => L i.val) F K.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i)) *f K b‖^2 ≤
    (∏ i : {i // i∉T},256*(columnDyadicLength (H i.val)+1:ℝ))^2*E := by
  let g := fun b (K : inactiveRowSet rows L T F b) =>
    f ⟨K.val,(Finset.mem_filter.mp K.property).1⟩ ⟨b,(Finset.mem_filter.mp K.property).2⟩
  exact (show ∑ K : rows,‖∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val, (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val _) *f K b‖^2 = ∑ K∈rows,‖∑ b : ∀ i : {i // i∉T},L i.val, (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val _) * (if hk:K∈inactiveRowSet rows L T F b then g b _ else 0)‖^2 by
      rw [←Finset.sum_coe_sort rows]
      apply Finset.sum_congr rfl
      intro K hK
      rw [show ∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val, (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i)) *(f K) b = ∑ b : ∀ i : {i // i∉T},L i.val, (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b i)) * if hk:K.val∈inactiveRowSet rows L T F b then (f K) ⟨b,(Finset.mem_filter.mp hk).2⟩ else 0 by
          let ok := fun b : ∀ i : {i // i∉T},L i.val =>
            IsCoprime K.val (∏ i : {i // i∉T},(b i).val) ∧ ∀ j i,(b i).val≠F j
          let wt := fun b : ∀ i : {i // i∉T},L i.val =>
            (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)* ∏ i : {i // i∉T},w i.val (b i)
          calc
            _ = _ := sum_subtype_dite_decidable ok (fun b hb => wt b*(f K) ⟨b,hb⟩)
            _ = _ := by
              apply Finset.sum_congr rfl
              intro b hb
              by_cases hc : ok b
              · have hk : K.val∈inactiveRowSet rows L T F b := Finset.mem_filter.mpr ⟨K.property,hc⟩
                grind
              grind]).trans_le (original_inactive_restricted_energy rows L T F H hzero hH w hw g E hE hf)
