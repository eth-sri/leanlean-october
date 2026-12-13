module
public import Glennie.Measurements

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

private theorem word_span : Submodule.span ℝ (Set.range nativeWordValues) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  have h (i) : inner (nativeWordValues i) x = 0 := hx _ (Submodule.subset_span ⟨i,rfl⟩)
  clear hx
  norm_num [Fin.forall_fin_succ, nativeWordValues, wordValues, f0, f1, f2, nativeMarks,
    witnessX, witnessY, inner_coordinates,flat_coord,jordan_coord,oct_coord] at h
  ext <;> simp <;> linarith only [h]

/-- The native word certificate supplies a unique unit-, mark-, product- and
metric-preserving embedding into the ambient carrier. -/
theorem finite_word_marked_recognition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (a : Fin 3 → E) (j : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (h : Match27 e a j) :
    ∃! L : Albert →ₗ[ℝ] E,
      L 1 = e ∧
      (∀ i : Fin 3, L (nativeMarks i) = a i) ∧
      (∀ x y : Albert, L (jordan x y) = j (L x) (L y)) ∧
      (∀ x y : Albert, Inner.inner ℝ (L x) (L y) = inner x y) ∧
      Function.Injective L ∧ LinearMap.range L = generated e a j := by
  let b := basisOfTopLeSpanOfCardEqFinrank nativeWordValues word_span.ge
    (by simp [albert_finrank])
  let w := candidateWordValues e a j
  let L := b.constr ℝ w
  have hb : ⇑b = nativeWordValues := coe_basisOfTopLeSpanOfCardEqFinrank ..
  have hw (i) : L (nativeWordValues i) = w i := by rw [← hb]; exact b.constr_basis ℝ w i
  have hu : L 1 = e := hw 0
  have hm (i) : L (nativeMarks i) = a i := by
    fin_cases i
    · exact hw 1
    · exact hw 2
    · exact hw 3
  have gram (x y) : Inner.inner ℝ (L x) (L y) = inner x y := by
    have he : (innerₗ E).compl₁₂ L L = innerₗ Albert := by
      refine b.ext fun i => b.ext fun k => ?_
      rw [hb, LinearMap.compl₁₂_apply, hw, hw]
      exact h.gram i k
    exact DFunLike.congr_fun (DFunLike.congr_fun he x) y
  have hp (x y) : L (jordan x y) = j (L x) (L y) := by
    have he : jordanLinear.compr₂ L = j.compl₁₂ L L := by
      refine b.ext fun i => b.ext fun k => ?_
      rw [hb,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,hw,hw]
      let u := jordan (nativeWordValues i) (nativeWordValues k)
      let v := j (w i) (w k)
      have hm : (innerₗ E v).comp L = innerₗ Albert u := by
        refine b.ext fun l => ?_
        rw [hb,LinearMap.comp_apply,hw]
        exact h.mixed i k l
      have hv : Inner.inner ℝ v (L u) = inner u u := DFunLike.congr_fun hm u
      have hs : Inner.inner ℝ v v = inner u u := h.product_sq i k
      change L u = v
      rw [← sub_eq_zero, ← _root_.inner_self_eq_zero (𝕜 := ℝ), _root_.inner_sub_left,
        _root_.inner_sub_right, _root_.inner_sub_right, real_inner_comm v (L u), gram, hv, hs]; ring
    exact DFunLike.congr_fun (DFunLike.congr_fun he x) y
  refine ⟨L,⟨hu,hm,hp,gram,?_,le_antisymm ?_ ?_⟩,?_⟩
  · apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (inner_self_eq_zero x).mp (by rw [← gram, LinearMap.mem_ker.mp hx, _root_.inner_zero_left])
  · rw [LinearMap.range_eq_map, ← word_span, Submodule.map_span, ← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply,hw]
    apply Submodule.mem_sInf.mpr
    rintro K ⟨h1,ha,hj⟩
    fin_cases i <;> simp [w,candidateWordValues,wordValues] <;>
      repeat' first | exact h1 | apply ha | apply hj
  · refine sInf_le ⟨⟨1,hu⟩,fun i => ⟨_,hm i⟩,?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨_,hp x y⟩
  · rintro J ⟨h1,ha,hj,_⟩
    refine b.ext fun i => ?_
    rw [hb, hw]
    fin_cases i <;> simp [w,candidateWordValues,nativeWordValues,wordValues,h1,ha,hj]

end Glennie.SubmissionR03
