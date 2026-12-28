module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerCanonical

public section

namespace OAI

open CompletedGauss FirstPassCubeLabels SecondPassArithmetic SevenEighths.InverseMoment SevenEighths.InverseInitialArithmetic

namespace SevenEighths.InverseInitialEnergyCallerFamily

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem fresh_initial_split_fixed_family
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (G E V) (hE : E⊆G) (d t)
    (hd : Ideal.span {d}=sourceIdeal p E) (ht : Ideal.span {t}=sourceIdeal p (G\E)) :
    ∃ u : Eisˣ, d= u *primaryGenerator (sourceIdeal p E) ∧
      ∀ (F : Finset ι) (Ψ : Eis →* ℂ) (j h : Eis)
        (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (W : ℝ→ℂ) (X : ℝ),
      ∑ N∈(F\V).powerset,
        secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
          (fun U=>primeMark slots lists a (G∪V∪U)*W (primeProductNorm p U/X)) N =
      ∑ J∈slots.powerset,primeMark J lists a (G∪V)*
        finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*primaryGenerator (sourceIdeal p (G\E)))
          (primaryGenerator (sourceIdeal p E*sourceIdeal p V))
          (primaryGenerator (sourceIdeal p E)*(u ^5*h)) (slots\J) lists a W X := by
  obtain ⟨u,hu,hnorm⟩ := show ∃ u : Eisˣ, d=(u:Eis)*primaryGenerator (sourceIdeal p E) ∧ ∀ (F : Finset ι) (Ψ : Eis →* ℂ) (j h : Eis) (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (W : ℝ→ℂ) (X : ℝ), finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*t) (d*∏ i∈V,p i) (d*h) slots lists a W X = finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*primaryGenerator (sourceIdeal p (G\E))) (primaryGenerator (sourceIdeal p E*sourceIdeal p V)) (primaryGenerator (sourceIdeal p E)*((u:Eis)^5*h)) slots lists a W X by
      have hgen : primaryGenerator (sourceIdeal p E)≠0 := by
        rw [sourceIdeal_gen p hp hpr]
        exact Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)
      obtain ⟨u,hu⟩ := generator_eq_unit_primary (sourceIdeal p E) d hd hgen
      refine ⟨u,hu,?_⟩
      intro F Ψ j h slots lists a W X
      obtain ⟨v,hv,hcol⟩ := initial_poisson_child_normalized p hp hcop hg hpr G E V Ψ j d t h hd ht
      have huv : v=u := by
        apply Units.val_injective
        exact mul_right_cancel₀ hgen (hv.symm.trans hu)
      subst v
      unfold finiteCanonicalMarkedRow fixedChildRow
      grind
  refine ⟨u,hu,?_⟩
  intro F Ψ j h slots lists a W X
  have hV : primeProductNorm p V≠0 := (primeProductNorm_pos p hp V).ne'
  have he := show ∑ N∈(F\V).powerset, secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h) (fun U=>primeMark slots lists a (G∪V∪U)*W (primeProductNorm p (V∪U)/(primeProductNorm p V*X))) N = ∑ J∈slots.powerset,primeMark J lists a (G∪V)* finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*t) (d*∏ i∈V,p i) (d*h) (slots\J) lists a W (primeProductNorm p V*X /primeProductNorm p V) by
      rw [show ∑ N∈(F\V).powerset, secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h) (fun U=>primeMark slots lists a (G∪V∪U)* W (primeProductNorm p (V∪U)/(primeProductNorm p V*X))) N = ∑ J∈slots.powerset,primeMark J lists a (G∪V)* finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*t) (d*∏ i∈V,p i) (d*h) (slots\J) (fun i=>lists i\G) a W (primeProductNorm p V*X /primeProductNorm p V) by
          simpa only [secondChildSum,one_mul,←Finset.union_assoc] using
            secondChildSum_marked_fixed_pool p hp hcop hg F V G Ψ j t 1 1 d h slots lists a W (primeProductNorm p V*X)]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [finiteCanonicalMarkedRow_restore_lists p hp hcop hg F G Ψ (j*t)
        (d*∏ i∈V,p i) (d*h) (slots\J) lists a W (primeProductNorm p V*X /primeProductNorm p V)
        (by
            intro i hi
            by_cases hiE : i∈E
            · have hh := (Ideal.span {p i}).mul_mem_left (j*t * ∏ k∈V,p k) (show d∈Ideal.span {p i} by
                  apply Ideal.dvd_iff_le.mp (source_prime_dvd p E i hiE)
                  rw [←hd]
                  simp)
              convert hh using 1 ; ring
            · have hit : i∈G\E := Finset.mem_sdiff.mpr ⟨hi,hiE⟩
              have hh := (Ideal.span {p i}).mul_mem_left (j*(d*∏ k∈V,p k)) (show t∈Ideal.span {p i} by
                  apply Ideal.dvd_iff_le.mp (source_prime_dvd p (G\E) i hit)
                  rw [←ht]
                  simp)
              convert hh using 1 ; ring)]
  rw [show primeProductNorm p V*X/primeProductNorm p V=X by field_simp] at he
  calc
    _ = ∑ N∈(F\V).powerset,
        secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
          (fun U=>primeMark slots lists a (G∪V∪U)*
            W (primeProductNorm p (V∪U)/(primeProductNorm p V*X))) N := by
      apply Finset.sum_congr rfl
      intro N hN
      have hdN : Disjoint V N := Finset.disjoint_left.mpr (by
        grind)
      simp only [secondChildColumn]
      rw [primeProductNorm_union p V N hdN]
      grind
    _ = _ := by
      grind
