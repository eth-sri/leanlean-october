module

public import OAI.NumberTheory.DirichletL.MeanSquare.PoissonSource
public import OAI.NumberTheory.DirichletL.CubicSieve.QuantitativePassage

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField

namespace SecondPassArithmetic

open FirstPassCubeLabels

variable {ι : Type*} [DecidableEq ι] (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal] (hg : ∀i,lambda∉Ideal.span {p i})

omit [DecidableEq ι] in
lemma multiplicityRow_support (B) (v : ι→₀ℕ) (hv : v.support⊆B) (z:O) :
    multiplicityRow (fun i=>Ideal.span {p i}) hg B v z =
      multiplicityRow (fun i=>Ideal.span {p i}) hg v.support v z := by
  unfold multiplicityRow
  symm
  apply Finset.prod_subset hv
  intro i hi hn
  simp only [show v i=0 by grind,pow_zero]

end SecondPassArithmetic

namespace CompletedDyadic

variable (ρ q : ℝ)

def ramifiedScale (m)  := ρ*q^m

theorem ramifiedScale_pos (hρ : 0<ρ) (hq : 0<q) (m) :
    0<ramifiedScale ρ q m := by unfold ramifiedScale; positivity

end CompletedDyadic

namespace CompletedGauss

theorem finite_tsum_energy_bound {κ α } [Fintype κ]
    (f : α→κ→ℂ) (g) (hg0 : ∀i,0≤g i) (hg : Summable g)
    (hbound : ∀i, ∑k,‖f i k‖^2 ≤ g i ^2) :
    (∀k,Summable (fun i => ‖f i k‖)) ∧
    ∑k,‖∑'i,f i k‖^2 ≤(∑'i,g i)^2 := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)
  let F : α→EuclideanSpace ℂ κ := fun i => e.symm (f i)
  have hF (i : α) : ‖F i‖≤g i := by
    apply (sq_le_sq₀ (norm_nonneg _) (hg0 i)).mp
    rw [EuclideanSpace.norm_sq_eq]
    exact hbound i
  have hpoint (k : κ) (i : α) : ‖f i k‖≤g i := by
    apply (sq_le_sq₀ (norm_nonneg _) (hg0 i)).mp
    exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖f i j‖) (Finset.mem_univ k)).trans
      (hbound i)
  have hsum (k : κ) : Summable (fun i => ‖f i k‖) :=
    hg.of_nonneg_of_le (fun i => norm_nonneg _) (hpoint k)
  have hfp : Summable f := Pi.summable.mpr (fun k => (hsum k).of_norm)
  refine ⟨hsum,?_⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) (show ‖e.symm (fun k => ∑'i,f i k)‖≤∑'i,g i by
      rw [←show ∑'i,F i =e.symm (fun k => ∑'i,f i k) by
          rw [show (fun i => F i)= fun i => e.symm (f i) from rfl,←e.symm.map_tsum]
          congr 1
          funext k
          exact Pi.tsum_apply hfp]
      exact tsum_of_norm_bounded hg.hasSum hF) 2
  rwa [EuclideanSpace.norm_sq_eq] at hs
