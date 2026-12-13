module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileCells

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile

section
open InverseMomentFirstChildWindows InverseSecondSourceBlocks

section
variable (X : ℝ)

def physicalScales (k : SourceIndex) (l : ℕ) : Fin 9→ℝ :=
  rawScales k l (X/(dyadScale (k 0)*dyadScale (k 2)*dyadScale l))
    <| X/(dyadScale (k 1)*dyadScale (k 2)*dyadScale l)

lemma physicalScales_pos (hX : 0<X) (k : SourceIndex) (l : ℕ) :
    ∀i,0<physicalScales X k l i := by
  apply rawScales_pos
  · exact div_pos hX <| mul_pos (mul_pos (dyadScale_pos _) <| dyadScale_pos _) <| dyadScale_pos _
  · exact div_pos hX <| mul_pos (mul_pos (dyadScale_pos _) <| dyadScale_pos _) <| dyadScale_pos _

lemma physicalScales_products (k : SourceIndex) (l : ℕ) :
    physicalScales X k l 0*physicalScales X k l 2*physicalScales X k l 5*physicalScales X k l 7=X ∧
    physicalScales X k l 1*physicalScales X k l 2*physicalScales X k l 5*physicalScales X k l 8=X := by
  constructor
  · exact mul_div_cancel₀ X <| ne_of_gt <| mul_pos (mul_pos (dyadScale_pos _) <| dyadScale_pos _) <| dyadScale_pos _
  · exact mul_div_cancel₀ X <| ne_of_gt <| mul_pos (mul_pos (dyadScale_pos _) <| dyadScale_pos _) <| dyadScale_pos _

end

theorem physicalScales_rpow (Z r : ℝ) (hZ : 1<Z) (k : SourceIndex) (l : ℕ) :
    physicalScales (Z^r) k l=fun i=>Z^![Real.logb Z (dyadScale <| k 0),
      Real.logb Z (dyadScale <| k 1),Real.logb Z (dyadScale <| k 2),
      Real.logb Z (dyadScale <| k 3),Real.logb Z (dyadScale <| k 4),Real.logb Z (dyadScale l),
      Real.logb Z (dyadScale <| k 5),
      r-Real.logb Z (dyadScale <| k 0)-Real.logb Z (dyadScale <| k 2)-Real.logb Z (dyadScale l),
      r-Real.logb Z (dyadScale <| k 1)-Real.logb Z (dyadScale <| k 2)-Real.logb Z (dyadScale l)] i := by
  have hz := zero_lt_one.trans hZ
  have he (n : ℕ) :=
    Real.rpow_logb hz (ne_of_gt hZ) <| dyadScale_pos n
  funext i
  fin_cases i <;> simp [physicalScales,rawScales,he,Real.rpow_sub hz,div_div]

end
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels InverseMomentFirstChildWindows
open InverseMomentFirstProfileUniform

theorem original_cell_windows (g₁ g₂ : 𝒮ℂ) (m₁ m₂ bcap : ℝ)
    (Bρ : Fin 9→ℝ)
    (hm₁ : 0≤m₁) (hm₂ : 0≤m₂)
    (hg₁ : Function.support g₁⊆Set.Icc (-m₁) m₁)
    (hg₂ : Function.support g₂⊆Set.Icc (-m₂) m₂)
    (hBρ : ∀i,0≤Bρ i) :
    ∃(w₁ w₂ : 𝒮ℂ)(U₀ : Fin 9→𝒮ℂ)(M₀ : Fin 9→ℝ)(a b : ℝ),
      0<a ∧ a≤b ∧ HasCompactSupport (w₁ : ℝ→ℂ) ∧ HasCompactSupport (w₂ : ℝ→ℂ) ∧
      tsupport (w₁ : ℝ→ℂ)⊆Set.Icc a b ∧ tsupport (w₂ : ℝ→ℂ)⊆Set.Icc a b ∧
      (∀i,0≤M₀ i) ∧ (∀i,HasCompactSupport (U₀ i : ℝ→ℂ)) ∧
      (∀i,Function.support (U₀ i)⊆Set.Icc (-M₀ i) (M₀ i)) ∧
      ∀{ι : Type*}[DecidableEq ι]
      (p : ι→Eis)(_hp : ∀i,p i≠0)[MaximalSpans p]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals) (Y : ℝ)
      (C₁ C₂ : OriginalIndex ι→Finset ι→ℂ) (k : SourceIndex) (l : ℕ) (T₁ T₂ : ℝ)
      (ρ : Fin 9→ℝ)(c₁ c₂ θ₁ θ₂ : ℝ),
      0<T₁ → 0<T₂ → (∀i,|ρ i|≤Bρ i) →
      1≤c₁ → c₁≤bcap → 1≤c₂ → c₂≤bcap →
      let source := sourceCell (originalNorms p)
        (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) k
      let F := pool
      let selector : OriginalIndex ι→Finset ι→ℂ := fun _=>commonSelector p (fun _=>1) l
      let A₁ := leftNorm p
      let A₂ := rightNorm p
      let C := commonNorm p
      let R := activeNorm p
      let d := fun x : OriginalIndex ι=>divisorElement p x.1
      let h := fun x : OriginalIndex ι=>x.2.2
      let s := rawScales k l T₁ T₂
      (∀x∈source,∀j∈firstCommonIndices F,
        selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j≠0 →
        positiveSource g₁ c₁ θ₁ (A₁ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.1/(s 0*s 2*s 5*s 7))≠0 →
        w₁ (primeProductNorm p j.2.2.1/s 7)=1) ∧
      (∀x∈source,∀j∈firstCommonIndices F,
        selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j≠0 →
        positiveSource g₂ c₂ θ₂ (A₂ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.2/(s 1*s 2*s 5*s 8))≠0 →
        w₂ (primeProductNorm p j.2.2.2/s 8)=1) ∧
      (∀x∈source,∀j∈firstCommonIndices F,
        selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j≠0 →
        w₁ (primeProductNorm p j.2.2.1/s 7)≠0 → w₂ (primeProductNorm p j.2.2.2/s 8)≠0 →
        ∀i,U₀ i (firstRelativeLog (firstCommonNorms p (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) j) s i+ρ i)=1) := by
  obtain ⟨w₁,w₂,U,M,a,b,ha,hab,hwc₁,hwc₂,hws₁,hws₂,hM,hUc,hUs,he⟩ :=
    actual_first_child_windows g₁ g₂ m₁ m₂ bcap (fun _=>1) (fun _=>2) Bρ
      hm₁ hm₂ hg₁ hg₂ (by norm_num) (by norm_num) hBρ
  refine ⟨w₁,w₂,U,M,a,b,ha,hab,hwc₁,hwc₂,hws₁,hws₂,hM,hUc,hUs,?_⟩
  intro ι _ p hp _ hg pool Q labels Y C₁ C₂ k l T₁ T₂ ρ c₁ c₂ θ₁ θ₂
    hT₁ hT₂ hρ hc₁ hcb₁ hc₂ hcb₂ source F selector A₁ A₂ C R d h s
  apply he p hp hg source F selector C₁ C₂ A₁ A₂ C R d h s ρ c₁ c₂ θ₁ θ₂
    (rawScales_pos k l T₁ T₂ hT₁ hT₂) hρ hc₁ hcb₁ hc₂ hcb₂
  intro x hx j hj hn
  exact actual_original_cell_ratios p hp hg _ (fun _ _=>1) C₁ C₂
    (leftNorm p) (rightNorm p) (commonNorm p) (activeNorm p)
    (divisorElement p ·.1) (·.2.2)
    (original_source_norms_ge_one p hp pool Q labels Y) k l T₁ T₂ x hx j hn

end OAI.SevenEighths.InverseMomentFirstOriginalProfile
