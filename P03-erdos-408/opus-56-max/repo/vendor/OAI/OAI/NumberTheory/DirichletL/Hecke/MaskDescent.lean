module

public import OAI.NumberTheory.DirichletL.Moments.HeckeVolume
public import OAI.NumberTheory.DirichletL.Hecke.ModulusRefinement

public section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeMaskDescent

open HeckeFamily CenteredExceptionalProfile ConcretePrimeRowBridge UniqueFactorizationMonoid

local notation "O" => HeckeFamily.O

theorem exists_primitive_above (χ) (Q)
    (hdesc : FiniteConductor.FactorsThroughIdeal χ.residue
      (Q.map (Ideal.Quotient.mk χ.modulus))) :
    ∃ ψ, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      Q ≤ ψ.modulus ∧ InducedBy χ ψ := by
  let : Finite (O ⧸ χ.modulus) := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  obtain ⟨K,φ,hMK,hQK,hK,hprim,hnorm,hmask⟩ :=
    ConductorPresentation.exists_primitive_presentation_above_quotient
      χ.modulus χ.residue (Q.map (Ideal.Quotient.mk χ.modulus)) hdesc
  have hu : IdealCharacter.UnitInvariant K φ := by
    intro u
    simpa only [χ.unit_trivial u,u.isUnit.map (Ideal.Quotient.mk χ.modulus),ite_true] using (hmask u).symm
  refine ⟨Character.ofResidue K hK φ hu,hprim, (Ideal.le_comap_map).trans hQK, IdealCharacter.ofResidue_source_mask χ.modulus K χ.residue φ χ.unit_trivial hu hmask⟩

theorem fixed_inducing_mask_iff (χ χ') (r) (hr : r ≠ 0)
    (he : ∀ n, elementCoeff χ' n =
      if IsCoprime n r then elementCoeff χ n else 0) (Q) :
    (∃ ψ, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      Q ≤ ψ.modulus ∧ InducedBy χ' ψ) ↔
    ∃ ψ, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      Q ≤ ψ.modulus ∧ InducedBy χ ψ := by
  constructor
  · rintro ⟨ψ,hprim,hQ,hind⟩
    obtain ⟨ρ,hρ,hmod,hindρ⟩ := exists_primitive_above χ ψ.modulus
      (by
          let : Finite (O ⧸ χ.modulus) := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
          rw [FiniteConductor.factorsThroughIdeal_iff]
          intro u hu
          obtain ⟨q,hq,hqu⟩ := (Ideal.mem_map_iff_of_surjective
            (Ideal.Quotient.mk χ.modulus) Ideal.Quotient.mk_surjective).mp hu
          let a : O := 1+q
          have ha : Ideal.Quotient.mk χ.modulus a = (u : O ⧸ χ.modulus) := by
            rw [map_add,map_one,hqu];ring
          have hψa : Ideal.Quotient.mk ψ.modulus a = 1 := by
            simp only [a,map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hq,add_zero]
          let c := idealGenerator (χ.modulus*ψ.modulus)
          obtain ⟨t,htall⟩ := show ∃ t : O, IsCoprime (a+t*c) (r*goodLambda) by
              have hac : IsCoprime a c := (by
                    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
                    rw [show Ideal.span {c}=χ.modulus*ψ.modulus from span_idealGenerator _]
                    apply IsCoprime.mul_right
                    · exact (IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (ha ▸ u.isUnit)
                    · exact (IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (hψa ▸ isUnit_one))
              have hr := (mul_ne_zero hr goodLambda_prime.ne_zero)
              let : StrongNormalizationMonoid O := UniqueFactorizationMonoid.strongNormalizationMonoid
              let s := (normalizedFactors (r*goodLambda)).filter (fun p => ¬p ∣ a)
              refine ⟨s.prod, IsCoprime.symm ?_⟩
              apply isCoprime_of_prime_dvd (by grind)
              intro p hp hpr hpnew
              by_cases hpa : p ∣ a
              · exact (hp.dvd_or_dvd (by
                    convert dvd_sub hpnew hpa using 1
                    ring)).elim (show ¬p ∣ s.prod by
                        intro h
                        obtain ⟨q,hq,hpq⟩ := hp.exists_mem_multiset_dvd h
                        obtain ⟨hqr,hqa⟩ := Multiset.mem_filter.mp hq
                        exact hqa ((hp.associated_of_dvd (prime_of_normalized_factor q hqr) hpq).dvd'.trans hpa)) (fun h => hp.not_isUnit (hac.isUnit_of_dvd' hpa h))
              · obtain ⟨q,hq,hpq⟩ := exists_mem_normalizedFactors_of_dvd hr hp.irreducible hpr
                exact hpa (by convert dvd_sub hpnew (show p ∣ s.prod*c from dvd_mul_of_dvd_left (hpq.dvd.trans (Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hq,fun h => hpa (hpq.dvd.trans h)⟩))) c) using 1 ; ring)
          have ht := htall.of_mul_right_left
          let n := a+t*c
          have hmem : c ∈ χ.modulus*ψ.modulus := by
            rw [← span_idealGenerator (χ.modulus*ψ.modulus)]
            exact Ideal.subset_span (Set.mem_singleton _)
          have hnχ : Ideal.Quotient.mk χ.modulus n = u := by
            rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_left hmem),mul_zero,add_zero,ha]
          have heq := elementCoeff_eq_of_inducedBy χ' ψ hind n (by
              intro hz
              have hunit : IsUnit goodLambda := (htall.of_mul_right_right).isUnit_of_dvd'
                (by change goodLambda ∣ n; rw [hz]; exact dvd_zero _) (dvd_refl _)
              exact goodLambda_prime.not_isUnit hunit) ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (MulChar.apply_ne_zero_iff.mp (show elementCoeff χ' n ≠ 0 by
                  rw [he n,ite_eq_left ht]
                  exact MulChar.apply_ne_zero_iff.mpr (hnχ ▸ u.isUnit))))
          rw [he n,ite_eq_left ht] at heq
          change χ.residue (Ideal.Quotient.mk χ.modulus n) = ψ.residue (Ideal.Quotient.mk ψ.modulus n) at heq
          simpa only [hnχ,show Ideal.Quotient.mk ψ.modulus n = 1 by
              rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right hmem),mul_zero,add_zero,hψa],map_one] using heq)
    grind
  · rintro ⟨ψ,hprim,hQ,hind⟩
    exact ⟨ψ,hprim,hQ,by
        intro I
        by_cases hI : I = 0
        · grind
        by_cases hc : IsCoprime I χ'.modulus
        · have hn' := CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ' I |>.mpr ⟨hI,hc⟩
          let n := idealGenerator I
          have hn0 := idealGenerator_ne_zero I hI
          have hspan := span_idealGenerator I
          have hval' : elementCoeff χ' n = idealCoeff χ' I := by
            rw [← idealCoeff_span χ' hn0,hspan]
          have hval : elementCoeff χ n = idealCoeff χ I := by
            rw [← idealCoeff_span χ hn0,hspan]
          have hm := he n
          have hcr : IsCoprime n r := by
            grind
          rw [ite_eq_left hcr,hval',hval] at hm
          rw [ite_eq_left hc,hm,hind I,ite_eq_left ((CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ I).mp (hm ▸ hn') |>.2)]
        · have hz : idealCoeff χ' I = 0 := by
            by_contra hn
            exact hc ((CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ' I).mp hn).2
          grind⟩
