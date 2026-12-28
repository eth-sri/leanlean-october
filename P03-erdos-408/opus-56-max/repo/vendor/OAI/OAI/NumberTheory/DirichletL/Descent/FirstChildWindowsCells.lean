module

public import OAI.NumberTheory.DirichletL.Descent.FirstChildWindowsActual
public import OAI.NumberTheory.DirichletL.Inversion.SecondSourceBlocks

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstChildWindows

open InverseMoment FirstPassCubeLabels

open InverseSecondSourceBlocks (dyadIndex dyadScale dyadScale_pos dyadIndex_bounds)

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

abbrev SourceIndex := Fin 6→ℕ

section
variable {κ : Type*}

def sourceNorms (A₁ A₂ C R : κ→ℝ) (d h : κ→O) (x : κ) : Fin 6→ℝ :=
  ![A₁ x,A₂ x,C x,‖eisEmbedding (d x)‖^2,R x,‖eisEmbedding (h x)‖^2]

def sourceIndex (q : κ→Fin 6→ℝ) (x : κ) : SourceIndex := fun i=>dyadIndex (q x i)

end

def sourceCell {κ } [DecidableEq κ] (q : κ→Fin 6→ℝ) (S : Finset κ) (k) :=
  S.filter (fun x=>sourceIndex q x=k)

def commonSelector {ι } [DecidableEq ι] (p : ι→O) (selector : Finset ι→ℂ) (l) (D)  :=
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

section
variable {κ : Type*}

lemma sourceNorms_ge_one (A₁ A₂ C R : κ→ℝ) (d h : κ→O) (x : κ)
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

lemma sourceCell_ratios [DecidableEq κ] (q) (S)
    (hq : ∀x∈S,∀i,1≤q x i) (k) (x : κ) (hx : x∈sourceCell q S k) (i) :
    q x i/dyadScale (k i)∈Set.Icc 1 2 := by
  obtain ⟨hxs,hindex⟩ := Finset.mem_filter.mp hx
  have hh := dyadIndex_bounds (q x i) (hq x hxs i)
  rw [show dyadIndex (q x i)=k i from congrFun hindex i] at hh
  exact ⟨(le_div_iff₀ (dyadScale_pos _)).mpr (by simpa using hh.1),
    (div_le_iff₀ (dyadScale_pos _)).mpr hh.2.le⟩

end

theorem actual_original_cell_ratios {ι κ } [DecidableEq ι] [DecidableEq κ]
    (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
    (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
    (S) (selector C₁ C₂ : κ→Finset ι→ℂ)
    (A₁ A₂ C R) (d h)
    (hq : ∀x∈S,∀i,1≤sourceNorms A₁ A₂ C R d h x i)
    (k) (l) (T₁ T₂) (x)
    (hx : x∈sourceCell (sourceNorms A₁ A₂ C R d h) S k) (j)
    (hn : commonSelector p (selector x) l j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j≠0) :
    ∀i,actualOuterRatios p (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) j (rawScales k l T₁ T₂) i∈Set.Icc 1 2 := by
  have hh := dyadIndex_bounds _ (SecondPassArithmetic.primeProductNorm_ge_one p hp j.2.1)
  rw [show dyadIndex (primeProductNorm p j.2.1)=l by
      by_contra he
      exact hn (by simp [commonSelector,he])] at hh
  intro i
  fin_cases i
  · exact sourceCell_ratios _ S hq k x hx 0
  · exact sourceCell_ratios _ S hq k x hx 1
  · exact sourceCell_ratios _ S hq k x hx 2
  · exact sourceCell_ratios _ S hq k x hx 3
  · exact sourceCell_ratios _ S hq k x hx 4
  · exact show primeProductNorm p j.2.1/dyadScale l∈Set.Icc 1 2 from ⟨(le_div_iff₀ (dyadScale_pos _)).mpr (by simpa using hh.1),
        (div_le_iff₀ (dyadScale_pos _)).mpr hh.2.le⟩
  · exact sourceCell_ratios _ S hq k x hx 5
