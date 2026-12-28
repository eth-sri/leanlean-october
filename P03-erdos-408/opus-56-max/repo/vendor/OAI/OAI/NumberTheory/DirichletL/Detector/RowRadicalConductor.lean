module

public import OAI.NumberTheory.DirichletL.PrimeRows.Conductor
public import OAI.NumberTheory.DirichletL.Hecke.LocalRamification

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeRowRadicalConductor

open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve UniqueFactorizationMonoid

local notation "O" => HeckeFamily.O

section
variable (I : Ideal O)

theorem idealRowHom_congr_radical (x y : O)
    (hxy : x-y ∈ I.radical) : idealRowHom x I = idealRowHom y I := by
  by_cases hI : I = 0
  · grind
  change (if I=0 then 0 else _) = if I=0 then 0 else _
  rw [ite_eq_right hI, ite_eq_right hI]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  unfold localRowValue
  split_ifs with hg
  · let : P.IsMaximal := hg.1
    congr 1
    exact Ideal.Quotient.eq.mpr (((Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)).radical_le_iff.mpr
          (((Ideal.mem_normalizedFactors_iff hI).mp hP).2)) hxy)
  · rfl

theorem radical_ne_bot (hI : I ≠ ⊥) : I.radical ≠ ⊥ := by
  intro h
  exact hI (bot_unique (h ▸ I.le_radical))

end

theorem movingNumeratorRow_radical_periodic (r : O)
    (hr : Supported (Ideal.span {r})) :
    CanonicalCoefficientClass.FactorsModulo (Ideal.span {r}).radical
      (movingNumeratorRow r hr) := idealRowHom_congr_radical _

theorem exists_row_character_radical (η) (m f z : O)
    (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m) :
    ∃ χ : Character,
      χ.modulus.absNorm ≤ η.modulus.absNorm * (Ideal.span {m}).absNorm *
        (Ideal.span {(72 : O)}).absNorm * (Ideal.span {f^4*z}).radical.absNorm ∧
      ∀ n : O, elementCoeff χ n = rowTwist (elementHom η) m f z n := by
  obtain ⟨u, a, b, r, hr, hpr, hx, _, _, _, _⟩ :=
    exists_actual_periodic_row (elementHom η) η.modulus η.modulus_ne_bot
      (elementHom_periodic η) (elementHom_norm η) m f z hm hf hz hmLam hm2
  change f^4*z = u*λ₀^a*2^b*r at hx
  let M := η.modulus * Ideal.span {m} * Ideal.span {72} * (Ideal.span {r}).radical
  refine ⟨HeckeRowClosure.rowCharacter M (mul_ne_zero
        (mul_ne_zero (mul_ne_zero η.modulus_ne_bot
          (Ideal.span_singleton_eq_bot.not.mpr hm))
          (Ideal.span_singleton_eq_bot.not.mpr (by norm_num)))
        (radical_ne_bot _ hr.1)) _ (by
            refine periodic_of_primary _ ?_ _ (actualPeriodicRow (elementHom η) m u a b r hr)
              (by
                  intro x y hxy
                  change (OAI.SevenEighths.HeckeRowClosure.elementHom η) x * coprimalityMask m x * numeratorBadTwist u a b r hr x *
                      movingNumeratorRow r hr x =
                    (OAI.SevenEighths.HeckeRowClosure.elementHom η) y * coprimalityMask m y * numeratorBadTwist u a b r hr y *
                      movingNumeratorRow r hr y
                  rw [(elementHom_periodic η) x y (Ideal.mul_le_left (Ideal.mul_le_left (Ideal.mul_le_left hxy))), coprimalityMask_periodic m x y (Ideal.mul_le_right (Ideal.mul_le_left (Ideal.mul_le_left hxy))),
                    numeratorBadTwist_periodic u a b r hr x y (Ideal.mul_le_right (Ideal.mul_le_left hxy)),
                    movingNumeratorRow_radical_periodic r hr x y (Ideal.mul_le_right hxy)])
              (rowTwist_unit_mul η m f z) ?_ (rowTwist_eq_actualPeriodicRow_primary _ _ _ _ hmLam hm2 u a b r hr hpr hx)
            · exact (Ideal.mul_le_left.trans Ideal.mul_le_right).trans
                ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (ActualEisensteinCubic.lambda_sq_dvd_three.trans ⟨24, by norm_num⟩)))
            · intro n hn
              apply rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2
              intro hs
              exact ((supported_span_iff n).mp hs).1 hn) (rowTwist_unit η m f z), ?_, ?_⟩
  · change M.absNorm ≤ _
    let : Finite (O ⧸ (Ideal.span {f^4*z}).radical) :=
      Ring.HasFiniteQuotients.finiteQuotient (radical_ne_bot _ (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero (pow_ne_zero _ hf) hz)))
    have hn := FiniteConductor.absNorm_le_of_le (Ideal.radical_mono (show Ideal.span {f^4*z} ≤ Ideal.span {r} by
        apply (Ideal.span_singleton_le_iff_mem _).mpr
        exact Ideal.mem_span_singleton.mpr ⟨u*λ₀^a*2^b, by grind⟩))
    simpa only [M, map_mul] using Nat.mul_le_mul_left
      (η.modulus.absNorm * (Ideal.span {m}).absNorm * (Ideal.span {72}).absNorm) hn
  · intro n
    rw [elementCoeff_rowCharacter]
    split_ifs with hn
    · rfl
    · exact Eq.symm (not_not.mp (fun h => hn
        ((rowTwist_nonzero_unit η m f z n hmLam hm2 u a b r hx h).map (Ideal.Quotient.factor (Ideal.mul_mono_right (Ideal.span {r}).le_radical)))))

section
variable (χ θ : Character)

theorem primitive_of_equal_elements
    (hel : ∀ n, elementCoeff χ n = elementCoeff θ n) :
    ∃ ψ, χ.modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      ψ.modulus.absNorm ≤ θ.modulus.absNorm ∧
      ∀ I, idealCoeff χ I =
        if IsCoprime I χ.modulus then idealCoeff ψ I else 0 := by
  have hθ : CanonicalCoefficientClass.FactorsModulo θ.modulus (elementHom χ) := by
    intro x y hxy
    change elementCoeff χ x = elementCoeff χ y
    rw [hel x, hel y]
    exact elementHom_periodic θ x y hxy
  let M := χ.modulus ⊔ θ.modulus
  have hM : M ≠ ⊥ := fun h => χ.modulus_ne_bot (bot_unique (h ▸ le_sup_left))
  have hG := show CanonicalCoefficientClass.FactorsModulo (χ.modulus ⊔ θ.modulus) (elementHom χ) by
      intro x y hxy
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxy
      calc
        _ = (elementHom χ) (x-a) := (elementHom_periodic χ) _ _ (by grind)
        _ = _ := hθ _ _ (by grind)
  have hu : ∀ u : Oˣ, elementHom χ u = 1 := fun u => χ.unit_trivial u
  let ρ := HeckeRowClosure.rowCharacter M hM (elementHom χ) hG hu
  have hr (n : O) : elementCoeff ρ n = elementCoeff χ n := by
    change elementCoeff (HeckeRowClosure.rowCharacter M hM _ hG hu) n = _
    rw [elementCoeff_rowCharacter]
    split_ifs with hn
    · rfl
    · exact (show elementCoeff χ n = 0 by
          by_contra hne
          exact hn ((MulChar.apply_ne_zero_iff.mp hne).map (Ideal.Quotient.factor le_sup_left))).symm
  obtain ⟨ψ, hψ, hp, hn, hmask⟩ := exists_primitive_character ρ
  refine ⟨ψ, le_sup_left.trans hψ, hp, ?_, ?_⟩
  · let : Finite (O ⧸ θ.modulus) := Ring.HasFiniteQuotients.finiteQuotient θ.modulus_ne_bot
    exact hn.trans (FiniteConductor.absNorm_le_of_le (show θ.modulus ≤ M from le_sup_right))
  · intro I
    by_cases hI : I = 0
    · grind
    let n := ConcretePrimeRowBridge.idealGenerator I
    have hn0 : n ≠ 0 := ConcretePrimeRowBridge.idealGenerator_ne_zero I hI
    have hs : Ideal.span {n} = I := ConcretePrimeRowBridge.span_idealGenerator I
    by_cases hc : IsCoprime I χ.modulus
    · simpa only [show idealCoeff ρ I = idealCoeff χ I by rw [← hs, idealCoeff_span _ hn0, idealCoeff_span _ hn0, hr], show ρ.modulus = M from rfl, show IsCoprime I M from hs ▸ (IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mpr (hs.symm ▸ hc)).map (Ideal.Quotient.factor le_sup_left)), hc, ite_true] using hmask I
    · rw [ite_eq_right hc]
      simpa only [hc, ite_false] using idealCoeff_source_mask χ I

theorem equal_elements_excludePrimes
    (he : ∀ n, elementCoeff χ n = elementCoeff θ n)
    (S) (hS : ∀ P ∈ S, Prime P) (n) :
    elementCoeff (χ.excludePrimes S hS) n = elementCoeff (θ.excludePrimes S hS) n := by
  simp only [Character.excludePrimes, elementCoeff_refineModulus,
    IdealCharacter.isUnit_mk_iff_isCoprime, IsCoprime.mul_right_iff, show IsCoprime (Ideal.span {n}) χ.modulus ↔ IsCoprime (Ideal.span {n}) θ.modulus by
        have huχ : elementCoeff χ n ≠ 0 ↔ IsCoprime (Ideal.span {n}) χ.modulus :=
          MulChar.apply_ne_zero_iff.trans (IdealCharacter.isUnit_mk_iff_isCoprime _ _)
        have huθ : elementCoeff θ n ≠ 0 ↔ IsCoprime (Ideal.span {n}) θ.modulus :=
          MulChar.apply_ne_zero_iff.trans (IdealCharacter.isUnit_mk_iff_isCoprime _ _)
        grind, he n]

end

def fixedConductorConstant (S : Finset (Ideal O))  :=
  ProbeHighRowFamily.conductorConstant * (∏ P ∈ S, P).absNorm

section
variable {ι : Type*}

theorem prod_le_radical_prod_pow (T)
    (P : ι → Ideal O) (e : ι → ℕ) (he : ∀ i ∈ T, 1 ≤ e i) :
    ∏ i ∈ T, P i ≤ (∏ i ∈ T, P i ^ e i).radical := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Ideal.radical_mul, Ideal.radical_pow (P i) (by grind)]
    exact Ideal.mul_le_inf.trans (inf_le_inf (P i).le_radical
      (ih (fun j hj => he j (Finset.mem_insert_of_mem hj))))

theorem radical_norm_selected_deficit [Fintype ι]
    (I : Ideal O) (hI : I ≠ 0) (P : ι → Ideal O)
    (hP : ∀ i, Prime (P i)) (hdis : Function.Injective P)
    (e : ι → ℕ) (he : ∀ i, 1 ≤ e i) (hdiv : ∀ i, P i ^ e i ∣ I) :
    I.radical.absNorm * ∏ i, (P i).absNorm ^ (e i - 1) ≤ I.absNorm := by
  let (i : ι) : (P i).IsMaximal := (Ideal.isPrime_of_prime (hP i)).isMaximal (hP i).ne_zero
  obtain ⟨B, hB⟩ := Fintype.prod_dvd_of_coprime (show Pairwise (fun i j => IsCoprime (P i ^ e i) (P j ^ e j)) by
      intro i j hij
      exact (Ideal.isCoprime_of_isMaximal (hdis.ne hij)).pow) hdiv
  let : Finite (O ⧸ (∏ i, P i) * B) := Ring.HasFiniteQuotients.finiteQuotient (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (hP i).ne_zero)) (by grind))
  have hprod : (∏ i, P i) * ∏ i, P i ^ (e i-1) = ∏ i, P i ^ e i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_succ']
    grind
  calc
    _ ≤
        ((∏ i, P i) * B).absNorm * (∏ i, P i ^ (e i-1)).absNorm := by
      simpa only [map_prod, map_pow] using Nat.mul_le_mul_right
        (∏ i, (P i).absNorm ^ (e i-1)) (FiniteConductor.absNorm_le_of_le (by
                rw [hB, Ideal.radical_mul]
                exact Ideal.mul_le_inf.trans (inf_le_inf
                  (prod_le_radical_prod_pow Finset.univ P e (fun i _ => he i)) B.le_radical)))
    _ = I.absNorm := by
      grind

end

theorem fixedConductorConstant_pos (S)
    (hS : ∀ P ∈ S, Prime P) : 0 < fixedConductorConstant S := by
  have hnorm (I : Ideal O) (hI : I ≠ 0) : 0 < I.absNorm :=
    Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  unfold fixedConductorConstant ProbeHighRowFamily.conductorConstant
  exact mul_pos (mul_pos
    (hnorm _ (Ideal.span_singleton_eq_bot.not.mpr ProbeHighRowFamily.rowMaskElement_ne_zero))
    (hnorm _ (Ideal.span_singleton_eq_bot.not.mpr (by norm_num))))
    (hnorm _ (Finset.prod_ne_zero_iff.mpr (fun P hP => (hS P hP).ne_zero)))
