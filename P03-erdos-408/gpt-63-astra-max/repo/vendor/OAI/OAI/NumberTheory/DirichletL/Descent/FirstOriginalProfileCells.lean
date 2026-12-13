module

public import OAI.NumberTheory.DirichletL.Descent.FirstChildWindowsActual
public import OAI.NumberTheory.DirichletL.Inversion.SecondSourceBlocks
public import OAI.NumberTheory.DirichletL.Descent.PriorityProfile

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstChildWindows
open scoped Classical
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels
open InverseSecondSourceBlocks (dyadIndex dyadScale dyadScale_pos dyadIndex_bounds)
open ConcreteTraceCRT (eisEmbedding)

abbrev SourceIndex := Fin 6→ℕ

section
variable {κ : Type*}

def sourceNorms (A₁ A₂ C R : κ→ℝ) (d h : κ→Eis) (x : κ) : Fin 6→ℝ :=
  ![A₁ x,A₂ x,C x,‖eisEmbedding <| d x‖^2,R x,‖eisEmbedding <| h x‖^2]

def sourceIndex (q : κ→Fin 6→ℝ) (x : κ) : SourceIndex := fun i=>dyadIndex <| q x i

def sourceCell [DecidableEq κ] (q : κ→Fin 6→ℝ) (S : Finset κ) (k : SourceIndex) :=
  S.filter fun x=>sourceIndex q x=k

end

def commonSelector {ι : Type*} [DecidableEq ι] (p : ι→Eis) (selector : Finset ι→ℂ) (l : ℕ) (D : Finset ι) : ℂ :=
  if dyadIndex (primeProductNorm p D)=l then selector D else 0

section
variable (k : SourceIndex) (l : ℕ) (T₁ T₂ : ℝ)

def rawScales : Fin 9→ℝ :=
  ![dyadScale (k 0),dyadScale (k 1),dyadScale (k 2),dyadScale (k 3),dyadScale (k 4),
    dyadScale l,dyadScale (k 5),T₁,T₂]

lemma rawScales_pos (h₁ : 0<T₁) (h₂ : 0<T₂) :
    ∀i,0<rawScales k l T₁ T₂ i := by
  intro i
  fin_cases i <;> first | exact dyadScale_pos _ | exact h₁ | exact h₂

end

lemma sourceNorms_ge_one {κ : Type*} (A₁ A₂ C R : κ→ℝ) (d h : κ→Eis) (x : κ)
    (hA₁ : 1≤A₁ x) (hA₂ : 1≤A₂ x) (hC : 1≤C x) (hR : 1≤R x)
    (hd : d x≠0) (hh : h x≠0) : ∀i,1≤sourceNorms A₁ A₂ C R d h x i := by
  intro i
  fin_cases i
  · exact hA₁
  · exact hA₂
  · exact hC
  · exact EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ hd
  · exact hR
  · exact EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ hh

lemma sourceCell_ratios {κ : Type*} [DecidableEq κ] (q : κ→Fin 6→ℝ) (S : Finset κ)
    (hq : ∀x∈S,∀i,1≤q x i) (k : SourceIndex) (x : κ) (hx : x∈sourceCell q S k) (i : Fin 6) :
    q x i/dyadScale (k i)∈Set.Icc 1 2 := by
  obtain ⟨hxs,hindex⟩ := Finset.mem_filter.mp hx
  have hh := dyadIndex_bounds (q x i) <| hq x hxs i
  have he : dyadIndex (q x i)=k i := congrFun hindex i
  rw [he] at hh
  exact ⟨le_div_iff₀ (dyadScale_pos _) |>.mpr <| by simpa using hh.1,
    div_le_iff₀ (dyadScale_pos _) |>.mpr hh.2.le⟩

theorem actual_original_cell_ratios {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
    (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (S : Finset κ) (selector C₁ C₂ : κ→Finset ι→ℂ)
    (A₁ A₂ C R : κ→ℝ) (d h : κ→Eis)
    (hq : ∀x∈S,∀i,1≤sourceNorms A₁ A₂ C R d h x i)
    (k : SourceIndex) (l : ℕ) (T₁ T₂ : ℝ) (x : κ)
    (hx : x∈sourceCell (sourceNorms A₁ A₂ C R d h) S k) (j : FirstCommonIndex ι)
    (hn : commonSelector p (selector x) l j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j≠0) :
    ∀i,actualOuterRatios p (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) j (rawScales k l T₁ T₂) i∈Set.Icc 1 2 := by
  have hl : dyadIndex (primeProductNorm p j.2.1)=l := by
    by_contra he
    exact hn <| by simp [commonSelector,he]
  have hh := dyadIndex_bounds _ <| SecondPassArithmetic.primeProductNorm_ge_one p hp j.2.1
  rw [hl] at hh
  have hD : primeProductNorm p j.2.1/dyadScale l∈Set.Icc 1 2 :=
    ⟨le_div_iff₀ (dyadScale_pos _) |>.mpr <| by simpa using hh.1,
      div_le_iff₀ (dyadScale_pos _) |>.mpr hh.2.le⟩
  intro i
  fin_cases i
  · exact sourceCell_ratios _ S hq k x hx 0
  · exact sourceCell_ratios _ S hq k x hx 1
  · exact sourceCell_ratios _ S hq k x hx 2
  · exact sourceCell_ratios _ S hq k x hx 3
  · exact sourceCell_ratios _ S hq k x hx 4
  · exact hD
  · exact sourceCell_ratios _ S hq k x hx 5

end OAI.SevenEighths.InverseMomentFirstChildWindows

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile

section
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
open CompletedHeight

abbrev OriginalIndex (ι : Type*) := Σ _ : FirstOriginalOuter ι,EisIdeal×Eis

variable {ι : Type*} [DecidableEq ι]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]

section
variable (x : OriginalIndex ι)

def leftNorm : ℝ := ‖eisEmbedding <| aLabel p x.1.1.support x.1.1.rightBit‖^2
def rightNorm : ℝ := ‖eisEmbedding <| aLabel p x.1.1.support x.1.1.leftBit‖^2
def commonNorm : ℝ := primeProductNorm p x.1.2.1

def activeNorm : ℝ := primeProductNorm p <| cubeActiveSupport x.1.1.support
  (fun i=>x.1.1.leftExponent i+x.1.1.rightExponent i) x.1.1.leftBit x.1.1.rightBit

end

def divisorElement (k : FirstOriginalOuter ι) : Eis := primeSubsetGenerator (spans p) k.2.2

section
variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals)

include hp in
theorem original_source_positive (Y : ℝ) :
    ∀x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y,
      0<leftNorm p x ∧ 0<rightNorm p x ∧ 0<commonNorm p x ∧ 0<activeNorm p x ∧
      divisorElement p x.1≠0 ∧ x.2.2≠0 := by
  intro x hx
  have hk := mem_firstRetainedSource p labels x.1.1 Y x.2 |>.mp (Finset.mem_sigma.mp hx).2 |>.2
  refine ⟨?_,?_,primeProductNorm_pos p hp _,primeProductNorm_pos p hp _,?_,Finset.mem_erase.mp hk |>.1⟩
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero
      <| primeProduct_ne_zero p hp _ _
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero
      <| primeProduct_ne_zero p hp _ _
  · exact primeSubsetGenerator_ne_zero _ _

include hp in
theorem original_source_norms_ge_one (Y : ℝ) :
    ∀x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y,
      ∀i,1≤InverseMomentFirstChildWindows.sourceNorms (leftNorm p) (rightNorm p) (commonNorm p)
        (activeNorm p) (divisorElement p ·.1) (·.2.2) x i := by
  intro x hx
  have hh := original_source_positive p hp pool Q labels Y x hx
  apply InverseMomentFirstChildWindows.sourceNorms_ge_one
  · exact element_norm_ge_one _ <| primeProduct_ne_zero p hp _ _
  · exact element_norm_ge_one _ <| primeProduct_ne_zero p hp _ _
  · exact primeProductNorm_ge_one p hp _
  · exact primeProductNorm_ge_one p hp _
  · exact hh.2.2.2.2.1
  · exact hh.2.2.2.2.2

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem original_weight_bound (β : EisIdeal→(ι→₀ℕ)→ℂ)
    (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (Γ Y : ℝ)
    (hΓ : 0≤Γ) (hβ : ∀I∈labels,∀v∈Q,‖β I v‖≤Γ) :
    ∀k∈firstOriginalOuter pool Q,∀x∈firstRetainedSource p labels k.1 Y,
      ‖firstOriginalWeight p β R k x‖≤Γ^2 := by
  intro k hk x hx
  have hb := mem_firstOriginalOuter pool Q k |>.mp hk
  exact firstOriginalWeight_norm_le p β R k x |>.trans
    <| reopenedPairCoefficient_bound Q labels β Γ hΓ hβ k.1 hb.1 k.2.1 x.1 (mem_firstRetainedSource p labels k.1 Y x |>.mp hx).1

end

theorem actual_old_profile (om : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support om⊆Set.Icc a b) (theta x : ℝ) (hx : 0<x) :
    InverseMomentFirstProfileUniform.positiveSource (priorityLogWindow om a b ha hs false) 1 theta x=
      normTwistedSource om theta x ∧
    InverseMomentFirstProfileUniform.positiveSource (priorityLogWindow om a b ha hs true) 1 (-theta) x=
      star (normTwistedSource om theta x) := by
  constructor
  · simp [InverseMomentFirstProfileUniform.positiveSource,priorityLogWindow,
      CubicReflectionKernel.logSchwartz_apply,Real.exp_log hx,normTwistedSource]
  · simp [InverseMomentFirstProfileUniform.positiveSource,priorityLogWindow,
      SecondPassIntegration.conjugateProfile_apply,CubicReflectionKernel.logSchwartz_apply,
      Real.exp_log hx,normTwistedSource,SecondPassIntegration.logPhase_conjugate]

end

section
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels CompletedHeight
open InverseMomentFirstProfileUniform
variable {ι κ : Type*} [DecidableEq ι]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
variable (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

include hp in
lemma physical_rows_congr_positive (F : Finset ι) (selector C₁ C₂ : Finset ι→ℂ)
    (W₁ W₂ V₁ V₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C R K : ℝ) (d h : Eis)
    (hA₁ : 0<A₁) (hA₂ : 0<A₂) (hC : 0<C)
    (h₁ : ∀x,0<x→W₁ x=V₁ x) (h₂ : ∀x,0<x→W₂ x=V₂ x) :
    firstBlockedPhysicalRows p hg F selector C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h=
      firstBlockedPhysicalRows p hg F selector C₁ C₂ V₁ V₂ Φ A₁ A₂ C R K d h := by
  unfold firstBlockedPhysicalRows
  apply Finset.sum_congr rfl
  intro j hj
  have he₁ := h₁ (A₁*C*primeProductNorm p j.2.1*primeProductNorm p j.2.2.1)
    <| mul_pos (mul_pos (mul_pos hA₁ hC) <| primeProductNorm_pos p hp _) <| primeProductNorm_pos p hp _
  simp [firstNormProfile,firstCommonNorms,he₁,h₂ (A₂*C*primeProductNorm p j.2.1*primeProductNorm p j.2.2.2)
    <| mul_pos (mul_pos (mul_pos hA₂ hC) <| primeProductNorm_pos p hp _) <| primeProductNorm_pos p hp _]

variable (S : Finset κ) (F : Finset ι) (selector C₁ C₂ : κ→Finset ι→ℂ) (w : κ→ℂ)
  (W₁ W₂ V₁ V₂ : ℝ→ℂ) (om : 𝒮ℂ) (a b : ℝ) (ha : 0<a) (hsom : Function.support om⊆Set.Icc a b)
  (Φ : 𝒮ℂ) (A₁ A₂ C R : κ→ℝ)

include hp in
lemma physical_family_congr_positive (K : ℝ)
    (d h : κ→Eis) (s : Fin 9→ℝ) (hs : ∀i,0<s i)
    (hpos : ∀x∈S,0<A₁ x ∧ 0<A₂ x ∧ 0<C x)
    (h₁ : ∀x,0<x→W₁ x=V₁ x) (h₂ : ∀x,0<x→W₂ x=V₂ x) :
    firstFamilyPhysicalRows p hg S F selector C₁ C₂ w W₁ W₂ Φ A₁ A₂ C R K d h s=
      firstFamilyPhysicalRows p hg S F selector C₁ C₂ w V₁ V₂ Φ A₁ A₂ C R K d h s := by
  unfold firstFamilyPhysicalRows
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  exact physical_rows_congr_positive p hp hg F (selector x) (C₁ x) (C₂ x) _ _ _ _ Φ
    (A₁ x) (A₂ x) (C x) (R x) K (d x) (h x) (hpos x hx).1 (hpos x hx).2.1 (hpos x hx).2.2
    (fun y hy=>h₁ _ <| div_pos hy <| mul_pos (mul_pos (mul_pos (hs 0) <| hs 2) <| hs 5) <| hs 7)
    fun y hy=>h₂ _ <| div_pos hy <| mul_pos (mul_pos (mul_pos (hs 1) <| hs 2) <| hs 5) <| hs 8

include hp in

theorem original_family_profiles (K X theta : ℝ)
    (d h : κ→Eis) (s : Fin 9→ℝ) (hs : ∀i,0<s i)
    (hpos : ∀x∈S,0<A₁ x ∧ 0<A₂ x ∧ 0<C x)
    (hX : 0<X) (hleft : s 0*s 2*s 5*s 7=X) (hright : s 1*s 2*s 5*s 8=X) :
    firstFamilyPhysicalRows p hg S F selector C₁ C₂ w
      (fun y=>star <| normTwistedSource om theta <| s 0*s 2*s 5*s 7*y/X)
      (fun y=>normTwistedSource om theta <| s 1*s 2*s 5*s 8*y/X) Φ A₁ A₂ C R K d h s=
    firstFamilyPhysicalRows p hg S F selector C₁ C₂ w
      (positiveSource (priorityLogWindow om a b ha hsom true) 1 <| -theta)
      (positiveSource (priorityLogWindow om a b ha hsom false) 1 theta) Φ A₁ A₂ C R K d h s := by
  apply physical_family_congr_positive p hp hg S F selector C₁ C₂ w _ _ _ _ Φ A₁ A₂ C R K d h s hs hpos
  · intro y hy
    rw [hleft,mul_div_cancel_left₀ y <| ne_of_gt hX]
    exact actual_old_profile om a b ha hsom theta y hy |>.2.symm
  · intro y hy
    rw [hright,mul_div_cancel_left₀ y <| ne_of_gt hX]
    exact actual_old_profile om a b ha hsom theta y hy |>.1.symm

end
open scoped Classical
open InverseMoment ActualEisensteinCubic InverseMomentFirstChildWindows InverseSecondSourceBlocks
variable {ι : Type*} [DecidableEq ι]
variable (p : ι→Eis) [MaximalSpans p]

def originalNorms (x : OriginalIndex ι) : Fin 6→ℝ :=
  sourceNorms (leftNorm p) (rightNorm p) (commonNorm p) (activeNorm p)
    (fun x=>divisorElement p x.1) (fun x=>x.2.2) x

def originalOuterCell (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) :
    Finset <| FirstOriginalOuter ι :=
  firstOriginalOuter pool Q |>.filter fun x=>∀i:Fin 5,
    dyadIndex (originalNorms p ⟨x,(1,1)⟩ i.castSucc)=k i.castSucc

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma originalNorms_outer (x : OriginalIndex ι) (i : Fin 5) :
    originalNorms p ⟨x.1,(1,1)⟩ i.castSucc=originalNorms p x i.castSucc := by
  unfold originalNorms sourceNorms
  fin_cases i <;> simp [Fin.castSucc,leftNorm,rightNorm,commonNorm,activeNorm]

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ))

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem original_cell_subset
    (labels : EisIdeals) (Y : ℝ) (k : SourceIndex) :
    sourceCell (originalNorms p)
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) k ⊆
    firstGlobalRetainedSource p (originalOuterCell p pool Q k) (fun _=>labels) (·.1) Y := by
  intro x hx
  obtain ⟨hxs,hk⟩ := Finset.mem_filter.mp hx
  obtain ⟨ho,hf⟩ := Finset.mem_sigma.mp hxs
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_filter.mpr ⟨ho,?_⟩,hf⟩
  intro i
  rw [originalNorms_outer p x i]
  exact congrFun hk i.castSucc

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma original_outer_cell_subset (k : SourceIndex) :
    originalOuterCell p pool Q k⊆firstOriginalOuter pool Q := Finset.filter_subset _ _

end OAI.SevenEighths.InverseMomentFirstOriginalProfile
