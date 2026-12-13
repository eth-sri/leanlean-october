module

public import OAI.NumberTheory.DirichletL.MeanSquare.PoissonSource
public import OAI.NumberTheory.DirichletL.CubicSieve.QuantitativePassage

@[expose] public noncomputable section

namespace OAI
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace SecondPassArithmetic
open FirstPassCubeLabels
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

omit [DecidableEq ι] in
lemma multiplicityRow_norm_le_one (B : Finset ι) (v : ι→ℕ) (z:O) :
    ‖multiplicityRow (spans p) hg B v z‖≤1 := by
  simp only [multiplicityRow,norm_prod,norm_pow]
  calc
    _ ≤ ∏i∈B,(1:ℝ) := by
      apply Finset.prod_le_prod₀ fun i hi=>by positivity
      intro i hi
      apply pow_le_one₀ <| norm_nonneg _
      exact FiniteRayExpansion.norm_char_le_one _ _
    _ = _ := by simp

omit [DecidableEq ι] in
lemma multiplicityRow_support (B : Finset ι) (v : ι→₀ℕ) (hv : v.support⊆B) (z:O) :
    multiplicityRow (spans p) hg B v z =
      multiplicityRow (spans p) hg v.support v z := by
  unfold multiplicityRow
  symm
  apply Finset.prod_subset hv
  intro i hi hn
  simp_all

end SecondPassArithmetic

namespace CompletedDyadic

def ramifiedScale (ρ q : ℝ) (m : ℕ) : ℝ := ρ*q^m

theorem ramifiedScale_pos (ρ q : ℝ) (hρ : 0<ρ) (hq : 0<q) (m : ℕ) :
    0<ramifiedScale ρ q m := by unfold ramifiedScale; positivity

end CompletedDyadic

namespace CompletedGauss

theorem finite_tsum_energy_bound {κ α : Type*} [Fintype κ]
    (f : α→κ→ℂ) (g : α→ℝ) (hg0 : ∀i,0≤g i) (hg : Summable g)
    (hbound : ∀i,(∑k,‖f i k‖^2)≤g i^2) :
    (∀k,Summable (‖f · k‖)) ∧
    (∑k,‖∑'i,f i k‖^2)≤(∑'i,g i)^2 := by
  let e := PiLp.continuousLinearEquiv 2 ℂ fun _ : κ => ℂ
  let F := fun i => e.symm <| f i
  have hF (i : α) : ‖F i‖≤g i := by
    apply sq_le_sq₀ (norm_nonneg _) (hg0 i) |>.mp
    rw [EuclideanSpace.norm_sq_eq]
    exact hbound i
  have hpoint (k : κ) (i : α) : ‖f i k‖≤g i := by
    apply sq_le_sq₀ (norm_nonneg _) (hg0 i) |>.mp
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖f i j‖) (Finset.mem_univ k) |>.trans
      <| hbound i
  have hsum (k : κ) : Summable (‖f · k‖) :=
    hg.of_nonneg_of_le (fun i => norm_nonneg _) <| hpoint k
  have he : (∑'i,F i)=e.symm (∑'i,f i ·) := by
    rw [show F=(fun i => e.symm <| f i) from rfl,←e.symm.map_tsum]
    congr 1
    funext k
    exact Pi.tsum_apply <| Pi.summable.mpr fun k => hsum k |>.of_norm
  have hn : ‖e.symm (∑'i,f i ·)‖≤∑'i,g i := by
    rw [←he]
    exact tsum_of_norm_bounded hg.hasSum hF
  refine ⟨hsum,?_⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [EuclideanSpace.norm_sq_eq] at hs
  exact hs

end CompletedGauss

end OAI
