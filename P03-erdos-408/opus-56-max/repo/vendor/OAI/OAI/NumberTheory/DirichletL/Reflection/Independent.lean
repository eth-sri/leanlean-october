module

public import OAI.NumberTheory.DirichletL.Reflection.Coefficient

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss LocalReflectionBrackets InverseMoment

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

noncomputable local instance independentFinite (P : Ideal Eis) [P.IsMaximal] : Fintype (Eis ⧸ P) := Fintype.ofFinite _

variable [∀ i, (Ideal.span {p i}).IsMaximal]

omit [Fintype ι] in
theorem ramifiedBlock_norm
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j) (S) (u) (m) :
    ‖ramifiedBlock hg j S u m‖ = 1 := by
  unfold ramifiedBlock
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  by_cases hj : j i =4
  · simp [unitArgumentFactor,hj]
  · rw [unitArgumentFactor,ite_eq_right hj]
    exact FiniteRayExpansion.norm_char_unit ((OAI.CompletedGauss.actualSextic (Ideal.span {p i}) ⋯ ^(j i +2))⁻¹) (Units.mk0 ((Ideal.Quotient.mk (Ideal.span {p i})) (↑u * λ₀ ^ m)) (unit_ramified_quotient_ne_zero _ (hg i) u m))

section
variable (D : ControlledStratumArithmetic p N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (hchar : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2) (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (j : ι → ℕ)
include D hchar hcop

theorem sourceRowPhase_norm_le_one (R F) (hd : Disjoint R F) (u) (m) :
    ‖sourceRowPhase s hp hg j R F u m‖ ≤ 1 := by
  rw [sourceRowPhase,norm_mul,norm_mul, show ‖residualWithFrozen hp hg c R F‖ = 1 by
      unfold residualWithFrozen
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro i hi
      simp only [norm_mul,norm_prod,norm_pow, show ‖residualPrimeScalar (p i) c (hp i) (hg i)‖ = 1 by
          have h := local_phase_norm D hp hg hchar i 1 (by decide)
          rw [controlled_residual_phase,norm_mul,norm_prod] at h
          have he : ∏ k ∈ Finset.univ.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k^4‖ = 1 := by
            apply Finset.prod_eq_one
            intro k hk
            rw [norm_pow,crossSymbol_norm hg hcop i k (Finset.mem_erase.mp hk).1.symm,one_pow]
          grind,one_mul]
      have hR : ∏ k ∈ R.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k‖^4 = 1 := by
        apply Finset.prod_eq_one
        grind [crossSymbol_norm]
      have hF : ∏ k ∈ F, ‖MixedCrossSeparation.crossSymbol p hg i k‖^4 = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        rw [crossSymbol_norm hg hcop i k (fun h => Finset.disjoint_left.mp hd hi (h ▸ hk)),one_pow]
      grind,
    ramifiedBlock_norm,one_mul,one_mul]
  exact frozenArgument_norm_le_one hg j F _

theorem sourceSlotPhase_norm_le_one (S F) (hd : Disjoint S F) (u) (m) :
    ‖sourceSlotPhase s hp hg j S F u m‖ ≤ 1 := by
  rw [sourceSlotPhase,norm_mul,norm_mul, show ‖markedWithFrozen hp hg c S F‖ = 1 by
      unfold markedWithFrozen
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro i hi
      simp only [norm_mul,norm_prod,norm_pow, show ‖markedPrimeScalar (p i) c (hp i) (hg i)‖ = 1 by
          have h := local_phase_norm D hp hg hchar i 0 (by decide)
          rw [controlled_marked_phase,norm_mul,norm_prod] at h
          have he : ∏ k ∈ Finset.univ.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k^2‖ = 1 := by
            apply Finset.prod_eq_one
            intro k hk
            rw [norm_pow,crossSymbol_norm hg hcop i k (Finset.mem_erase.mp hk).1.symm,one_pow]
          grind,one_mul]
      have hP : ∏ k ∈ S.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k‖^2 = 1 := by
        apply Finset.prod_eq_one
        grind [crossSymbol_norm]
      have hF : ∏ k ∈ F, ‖MixedCrossSeparation.crossSymbol p hg i k‖^2 = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        rw [crossSymbol_norm hg hcop i k (fun h => Finset.disjoint_left.mp hd hi (h ▸ hk)),one_pow]
      grind,
    ramifiedBlock_norm,one_mul,one_mul]
  exact frozenArgument_norm_le_one hg j F _

end

omit [Fintype ι] in
theorem ramifiedBlock_congr
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j j') (F)
    (hj : ∀ i ∈ F, j i = j' i) (u) (m) :
    ramifiedBlock hg j F u m = ramifiedBlock hg j' F u m := by
  unfold ramifiedBlock
  apply Finset.prod_congr rfl
  grind

variable (D : ControlledStratumArithmetic p N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))

theorem marked_sourceColumn_eq (hc : c ≠ 0)
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j) (S F) (hd : Disjoint S F)
    (u) (m) (n b) :
    sourceColumn D s hc hg (markedActiveExponent S j) F u m n b =
      sourceColumn D s hc hg j F u m n b := by
  unfold sourceColumn
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [markedActiveExponent,show i ∉ S from fun hs => Finset.disjoint_left.mp hd hs hi,ite_false]

theorem mixed_coefficient_hybrid_original_exponents
    (hp : ∀ i, p i ≠ 0) (hc : c ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hprimary : ∀ i, λ₀^2 ∣ p i-1) (R S F)
    (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F) (hu : R ∪ S ∪ F = Finset.univ)
    (j) (hRj : ∀ i ∈ R, j i = 1)
    (hR : CanonicalQuadraticSieve.Admissible (∏ i ∈ R, Ideal.span {p i}))
    (u) (m) (n b : Ideal Eis) (hb : primaryGenerator b ≠ 0) :
    s.amplitude u m n b *
      (star D.fixedFactor * ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U
        (s.modelDualNumerator u m n b)) *
      ∏ i, mixedActiveBracket hp hg j S D i (s.modelDualNumerator u m n b) =
    (-1)^S.card * sourceRowPhase s hp hg j R F u m * sourceSlotPhase s hp hg j S F u m *
      sourceFrozenPhase D s hp hg j F u m *
      sourceColumn D s hc hg j F u m n b *
      (Real.sqrt (Ideal.absNorm (∏ i ∈ S, Ideal.span {p i})) : ℂ)⁻¹ *
      CanonicalQuadraticSieve.quadraticRow (∏ i ∈ R, Ideal.span {p i}) (primaryGenerator (n*b)) *
      inverseCubicKernel (∏ i ∈ S, Ideal.span {p i}) n *
      (if IsCoprime (∏ i ∈ S, Ideal.span {p i}) b then 1 else 0) *
      if IsCoprime (∏ i ∈ R, Ideal.span {p i}) (∏ i ∈ S, Ideal.span {p i}) then 1 else 0 := by
  have hd : Disjoint S F := hF.mono_left Finset.subset_union_right
  have he := show s.amplitude u m n b * (star D.fixedFactor * ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U (s.modelDualNumerator u m n b)) * ∏ i, mixedActiveBracket hp hg j S D i (s.modelDualNumerator u m n b) = (-1:ℂ)^S.card * sourceRowPhase s hp hg (markedActiveExponent S j) R F u m * sourceSlotPhase s hp hg (markedActiveExponent S j) S F u m * sourceFrozenPhase D s hp hg (markedActiveExponent S j) F u m * sourceColumn D s hc hg (markedActiveExponent S j) F u m n b * (Real.sqrt (Ideal.absNorm (∏ i ∈ S, Ideal.span {p i}) : ℝ) : ℂ)⁻¹ * CanonicalQuadraticSieve.quadraticRow (∏ i ∈ R, Ideal.span {p i}) (primaryGenerator (n*b)) * inverseCubicKernel (∏ i ∈ S, Ideal.span {p i}) n * (if IsCoprime (∏ i ∈ S, Ideal.span {p i}) b then 1 else 0) * if IsCoprime (∏ i ∈ R, Ideal.span {p i}) (∏ i ∈ S, Ideal.span {p i}) then 1 else 0 by
      have hrj : ∀ i ∈ R, markedActiveExponent S j i = 1 := by
        intro i hi
        have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hRS hi hs
        simp only [markedActiveExponent,hn,ite_false,hRj i hi]
      have hsj : ∀ i ∈ S, markedActiveExponent S j i = 0 := by
        intro i hi
        simp only [markedActiveExponent,hi,ite_true]
      rw [mixed_model_coefficient,modelRowPhase_three_blocks D s hp hg hcop hprimary R S F hRS hF hu
          (markedActiveExponent S j) hrj hsj,
        frozenPhase_split D hp hg (markedActiveExponent S j) R S F hRS hF hu,← Finset.mul_sum,
        full_branch_sum_hybrid (fun i => Ideal.span {p i}) hg R S F hRS hF hu
          (markedActiveExponent S j) hrj hsj hR n b hb,ite_eq_left (show IsCoprime (∏ i ∈ R, Ideal.span {p i}) (∏ i ∈ S, Ideal.span {p i}) by
              apply IsCoprime.prod_left
              intro i hi
              apply IsCoprime.prod_right
              intro k hk
              exact hcop (fun h => Finset.disjoint_left.mp hRS hi (h ▸ hk))),mul_one]
      unfold sourceRowPhase sourceSlotPhase sourceFrozenPhase sourceColumn
      ring
  obtain ⟨hr,hs,hf⟩ := show sourceRowPhase s hp hg (markedActiveExponent S j) R F u m = sourceRowPhase s hp hg j R F u m ∧ sourceSlotPhase s hp hg (markedActiveExponent S j) S F u m = sourceSlotPhase s hp hg j S F u m ∧ sourceFrozenPhase D s hp hg (markedActiveExponent S j) F u m = sourceFrozenPhase D s hp hg j F u m by
      have hj : ∀ i ∈ F, markedActiveExponent S j i = j i := by
        intro i hi
        simp only [markedActiveExponent,show i ∉ S from fun hs => Finset.disjoint_left.mp hd hs hi,ite_false]
      simp only [sourceRowPhase,sourceSlotPhase,sourceFrozenPhase,
        show frozenArgument hg (OAI.SevenEighths.InverseMoment.markedActiveExponent S j) F = frozenArgument hg j F by
            unfold frozenArgument
            apply Finset.prod_congr rfl
            grind, show frozenCore hp hg c (OAI.SevenEighths.InverseMoment.markedActiveExponent S j) F = frozenCore hp hg c j F by
            unfold frozenCore
            apply Finset.prod_congr rfl
            grind,
        ramifiedBlock_congr hg _ _ F hj]
      simp
  grind [marked_sourceColumn_eq]
