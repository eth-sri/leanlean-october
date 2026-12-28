module

public import OAI.NumberTheory.DirichletL.Reflection.ThreeBlocks

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss LocalReflectionBrackets

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

variable [∀ i, (Ideal.span {p i}).IsMaximal]

section
variable (hg : ∀ i, λ₀ ∉ Ideal.span {p i})

def ramifiedBlock (j : ι → ℕ) (S) (u : Eisˣ) (m)  :=
  ∏ i ∈ S, unitArgumentFactor (actualSextic (Ideal.span {p i}) (hg i)) (j i)
    (Ideal.Quotient.mk _ (u.val*λ₀^m))

theorem ramifiedPhase_three_blocks (R P F)
    (hRP : Disjoint R P) (hF : Disjoint (R ∪ P) F) (hu : R ∪ P ∪ F = Finset.univ)
    (j) (hRj : ∀ i ∈ R, j i = 1) (hPj : ∀ i ∈ P, j i = 0)
    (u : Eisˣ) (m) :
    ramifiedBranchPhase (fun i => Ideal.span {p i}) hg j u m =
      ramifiedBlock hg (fun _ => 1) R u m * ramifiedBlock hg (fun _ => 0) P u m *
      ramifiedBlock hg j F u m := by
  rw [show ramifiedBranchPhase (fun i => Ideal.span {p i}) hg j u m = ramifiedBlock hg j R u m * ramifiedBlock hg j P u m * ramifiedBlock hg j F u m by
      unfold ramifiedBranchPhase ramifiedBlock
      rw [← Finset.prod_union hRP,← Finset.prod_union hF,hu]
      rfl]
  congr 2
  · apply Finset.prod_congr rfl
    grind
  · apply Finset.prod_congr rfl
    grind

end

theorem modelRowPhase_three_blocks
    (D : ControlledStratumArithmetic p N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hprimary : ∀ i, λ₀^2 ∣ p i-1) (R P F)
    (hRP : Disjoint R P) (hF : Disjoint (R ∪ P) F) (hu : R ∪ P ∪ F = Finset.univ)
    (j) (hRj : ∀ i ∈ R, j i = 1) (hPj : ∀ i ∈ P, j i = 0)
    (u) (m) :
    D.modelRowPhase s hp hg j u m =
      residualWithFrozen hp hg c R F * ramifiedBlock hg (fun _ => 1) R
        (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m) *
      (markedWithFrozen hp hg c P F * ramifiedBlock hg (fun _ => 0) P
        (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)) *
      (star D.fixedFactor * frozenPhase D hp hg j F * ramifiedBlock hg j F
        (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)) := by
  dsimp only [ControlledStratumArithmetic.modelRowPhase]
  rw [show D.activePhase hp hg j = residualWithFrozen hp hg c R F * markedWithFrozen hp hg c P F * frozenPhase D hp hg j F by
      let l : ι → ℂ := fun i => if i ∈ R then residualPrimeScalar (p i) c (hp i) (hg i)
        else markedPrimeScalar (p i) c (hp i) (hg i)
      let v : ι → ℂ := fun i => ((actualSextic (Ideal.span {p i}) (hg i))⁻¹ ^2) (D.sigma i)*
        phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) (j i) (D.epsilon i)
      rw [show D.activePhase hp hg j = (∏ i ∈ R ∪ P, v i)*frozenPhase D hp hg j F by
          change ∏ i, v i = (∏ i ∈ R ∪ P, v i)* ∏ i ∈ F, v i
          rw [← Finset.prod_union hF,hu],show ∏ i ∈ R ∪ P, v i = ∏ i ∈ R ∪ P, (∏ k ∈ Finset.univ.erase i, MixedCrossSeparation.crossSymbol p hg i k ^ if i ∈ R then 4 else 2)*l i by
          apply Finset.prod_congr rfl
          intro i hi
          by_cases hr : i ∈ R
          · simp only [v,hRj i hr,l,hr,ite_true]
            rw [controlled_residual_phase]
            ring
          · simp only [v,hPj i (by grind),l,hr,ite_false]
            rw [controlled_marked_phase]
            ring, show ∏ i ∈ R ∪ P, (∏ k ∈ Finset.univ.erase i, (OAI.MixedCrossSeparation.crossSymbol p hg) i k ^ if i ∈ R then 4 else 2)*l i = (∏ i ∈ R, (∏ k ∈ R.erase i, (OAI.MixedCrossSeparation.crossSymbol p hg) i k^4)*(l i*∏ k ∈ F, (OAI.MixedCrossSeparation.crossSymbol p hg) i k^4)) * (∏ i ∈ P, (∏ k ∈ P.erase i, (OAI.MixedCrossSeparation.crossSymbol p hg) i k^2)*(l i*∏ k ∈ F, (OAI.MixedCrossSeparation.crossSymbol p hg) i k^2)) * ∏ i ∈ R, ∏ k ∈ P, (OAI.MixedCrossSeparation.crossSymbol p hg) i k^4*(OAI.MixedCrossSeparation.crossSymbol p hg) k i^2 by
                let ll := fun i => l i*∏ k ∈ F, (OAI.MixedCrossSeparation.crossSymbol p hg) i k ^ if i ∈ R then 4 else 2
                rw [show ∏ i ∈ R ∪ P, (∏ k ∈ Finset.univ.erase i, (OAI.MixedCrossSeparation.crossSymbol p hg) i k ^ if i ∈ R then 4 else 2)*l i = ∏ i ∈ R ∪ P, (∏ k ∈ (R ∪ P).erase i, (OAI.MixedCrossSeparation.crossSymbol p hg) i k ^ if i ∈ R then 4 else 2)*ll i by
                    apply Finset.prod_congr rfl
                    intro i hi
                    have hn : i ∉ F := Finset.disjoint_left.mp hF hi
                    rw [show Finset.univ.erase i = (R ∪ P).erase i ∪ F by grind,Finset.prod_union (hF.mono_left (Finset.erase_subset _ _))]
                    ring,ordered_cross_partition_on (OAI.MixedCrossSeparation.crossSymbol p hg) ll 4 2 R P _ hRP rfl]
                congr 2
                · apply Finset.prod_congr rfl
                  grind
                · apply Finset.prod_congr rfl
                  intro i hi
                  have hn : i ∉ R := fun hr => Finset.disjoint_left.mp hRP hr hi
                  grind,
        show ∏ i ∈ R, ∏ k ∈ P, MixedCrossSeparation.crossSymbol p hg i k ^ 4 * MixedCrossSeparation.crossSymbol p hg k i ^ 2 = 1 by
            apply Finset.prod_eq_one
            intro i hi
            apply Finset.prod_eq_one
            intro k hk
            exact OAI.SevenEighths.InverseMoment.row_slot_cross_phase p hcop hg hprimary i k (fun h =>
              (Finset.disjoint_left.mp hRP) hi (h.symm ▸ hk)),mul_one]
      congr 2
      · apply Finset.prod_congr rfl
        grind
      · apply Finset.prod_congr rfl
        grind,
    ramifiedPhase_three_blocks hg R P F hRP hF hu j hRj hPj]
  ring
