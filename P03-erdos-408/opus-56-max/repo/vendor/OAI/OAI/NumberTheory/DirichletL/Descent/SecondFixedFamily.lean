module

public import OAI.NumberTheory.DirichletL.Descent.SecondSourceEncoding

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open scoped Classical

noncomputable section

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem secondChildColumn_drop_puncture (Ψ : Eis →* ℂ) (m d f k : Eis)
    (hd : d ∣ m*f) (H) (S) :
    secondChildColumn p hp hcop hg Ψ (m*d) f k H S =
      secondChildColumn p hp hcop hg Ψ m f k H S := by
  by_cases hz : ∃ i ∈ S, d ∈ Ideal.span {p i}
  · obtain ⟨i,hi,hdI⟩ := hz
    rw [secondChildColumn_zero_of_mask_label_mem p hp hcop hg Ψ (m*d) f k H S i hi (by exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hdI)),
      secondChildColumn_zero_of_mask_label_mem p hp hcop hg Ψ m f k H S i hi (by
          obtain ⟨a,ha⟩ := hd
          rw [ha]
          exact Ideal.mul_mem_right _ _ hdI)]
  · simp only [secondChildColumn,FirstPassCubeLabels.mask_mul _ hg S,show rowCoprimeMask (fun i => Ideal.span {p i}) S d = 1 by simp only [rowCoprimeMask,ite_eq_right hz],mul_one]

omit [DecidableEq σ] in
theorem finiteCanonicalMarkedRow_drop_puncture (F : Finset ι) (Ψ)
    (m d f k) (hd : d ∣ m*f)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ) (W) (X : ℝ) :
    finiteCanonicalMarkedRow p hp hcop hg F Ψ (m*d) f k slots lists a W X =
      finiteCanonicalMarkedRow p hp hcop hg F Ψ m f k slots lists a W X := by
  simp only [finiteCanonicalMarkedRow,fixedChildRow,secondChildColumn_drop_puncture p hp hcop hg Ψ m d f k hd]

omit [∀ (i : ι), (Ideal.span {p i}).IsMaximal] in
theorem actual_second_extracted_support_killed
    (B C G E V A) (hEG : E ⊆ G) (hA : A ⊆ B∪C ∪G)
    (v) (ε₁ ε₂) (hv : ∀ i ∈ B, 0 < v i) (m : Eis) :
    ∀ i ∈ A,
      m*b0Label p B v ε₁ ε₂ *secondMaskQuotient p E G hEG *
        ((∏ j ∈ C,p j)*jLabel p B v ε₁ ε₂ *
          primeSubsetGenerator (fun j => Ideal.span {p j}) E*∏ j ∈ V,p j) ∈ Ideal.span {p i} := by
  let r := secondMaskQuotient p E G hEG
  let e := primeSubsetGenerator (fun j => Ideal.span {p j}) E
  let T := m*b0Label p B v ε₁ ε₂ *r *
    ((∏ j ∈ C,p j)*jLabel p B v ε₁ ε₂ *e*∏ j ∈ V,p j)
  intro i hi
  apply Ideal.mem_span_singleton.mpr
  rcases Finset.mem_union.mp (hA hi) with hi|hi
  · rcases Finset.mem_union.mp hi with hi|hi
    · exact (Finset.dvd_prod_of_mem p hi).trans (by
        apply (cubeRadical_dvd_jLabel_b0 p B v ε₁ ε₂ hv).trans
        refine ⟨m*r*(∏ j ∈ C,p j)*e*∏ j ∈ V,p j,?_⟩
        ring)
    · exact (Finset.dvd_prod_of_mem p hi).trans (by
        refine ⟨m*b0Label p B v ε₁ ε₂*r*jLabel p B v ε₁ ε₂*e*∏ j ∈ V,p j,?_⟩
        ring)
  · exact (Finset.dvd_prod_of_mem p hi).trans (by
      rw [secondMaskQuotient_spec p E G hEG]
      refine ⟨m*b0Label p B v ε₁ ε₂*(∏ j ∈ C,p j)*jLabel p B v ε₁ ε₂*∏ j ∈ V,p j,?_⟩
      ring)

theorem actual_second_split_fixed_family
    (F B C D G E V A) (hCB : Disjoint C B) (hD : D ⊆ C∪B)
    (hEG : E ⊆ G) (hA : A ⊆ B∪C ∪G)
    (v) (ε₁ ε₂) (hv : ∀ i ∈ B, 0 < v i)
    (Ψ) (m k) (slots : Finset σ) (lists)
    (a) (W) (X) :
    let d := primeSubsetGenerator (fun i => Ideal.span {p i}) D
    let e := primeSubsetGenerator (fun i => Ideal.span {p i}) E
    let r := secondMaskQuotient p E G hEG
    let c := (∏ i ∈ C,p i)*jLabel p B v ε₁ ε₂
    canonicalMarkedSplit p hp hcop hg F V A Ψ
      (m*b0Label p B v ε₁ ε₂*d) r c d e k slots lists a W (primeProductNorm p V*X) =
      ∑ J ∈ slots.powerset, primeMark J lists a (A∪V) *
        finiteCanonicalMarkedRow p hp hcop hg F Ψ (m*b0Label p B v ε₁ ε₂ *r)
          (c*e*∏ i ∈ V,p i) (d*e*k) (slots\J) lists a W X := by
  dsimp only
  let d := primeSubsetGenerator (fun i => Ideal.span {p i}) D
  let e := primeSubsetGenerator (fun i => Ideal.span {p i}) E
  let r := secondMaskQuotient p E G hEG
  let c := (∏ i ∈ C,p i)*jLabel p B v ε₁ ε₂
  have hk := actual_second_extracted_support_killed p B C G E V A hEG hA v ε₁ ε₂ hv m
  unfold canonicalMarkedSplit
  rw [show m*b0Label p B v ε₁ ε₂*primeSubsetGenerator (fun i => Ideal.span {p i}) D *
      secondMaskQuotient p E G hEG = m*b0Label p B v ε₁ ε₂ *r *d from (by ring)]
  rw [show primeProductNorm p V*X/primeProductNorm p V = X by field_simp [(primeProductNorm_pos p hp V).ne']]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [finiteCanonicalMarkedRow_drop_puncture p hp hcop hg F Ψ _ d _ _ (by
      have hd := poisson_mask_generator_dvd p D (C∪B) hD
      rw [Finset.prod_union hCB] at hd
      have hb := cubeRadical_dvd_jLabel_b0 p B v ε₁ ε₂ hv
      apply (hd.trans (mul_dvd_mul_left (∏ i ∈ C,p i) hb)).trans
      refine ⟨m*r*e*∏ i ∈ V,p i,?_⟩
      ring), finiteCanonicalMarkedRow_restore_lists p hp hcop hg F A Ψ _ _ _ (slots\J) lists a W X hk]
