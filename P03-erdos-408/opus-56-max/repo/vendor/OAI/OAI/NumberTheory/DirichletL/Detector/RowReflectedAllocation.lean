module

public import OAI.NumberTheory.DirichletL.Detector.RowRadicalConductor
public import OAI.NumberTheory.DirichletL.Hecke.DyadicReflectedControl
public import OAI.NumberTheory.DirichletL.PrimeRows.DiskControl
public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedBin
public import OAI.NumberTheory.DirichletL.PrimeRows.PrincipalMask
public import OAI.NumberTheory.DirichletL.PrimeRows.Valuation

public section

namespace OAI

open Set Complex

open scoped Classical ComplexConjugate

namespace SevenEighths.ProbeRowReflectedAllocation

open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily HeckeFiniteDeletion HeckeReciprocalGrowth HeckeDeletionBounds ProbeRowRadicalConductor

lemma prod_rpow_nonneg {ι } (T) (q : ι → ℝ)
    (hq : ∀ i ∈ T, 0 ≤ q i) (A : ℝ) :
    (∏ i ∈ T, q i) ^ A = ∏ i ∈ T, q i ^ A := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hq i (Finset.mem_insert_self i T))
        (Finset.prod_nonneg (fun j hj => hq j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))]

theorem allocation_of_deficit {k } (q : Fin k → ℝ)
    (hq : ∀ i, 1 ≤ q i) (j : Fin k → ℕ) (hj : ∀ i, 2 ≤ j i)
    (N D a e : ℝ) (hN : 0 ≤ N) (ha : 51/100 ≤ a) (he : 0 < e)
    (hdef : N * ∏ i, q i ^ (j i-1) ≤ D) :
    N ^ (a-1/2+6*e) * ∏ i, q i ^ (-(1-a-6*e)) ≤
      D ^ (a-1/2+6*e) * ∏ i, q i ^ (-(1/2 : ℝ)) := by
  let A := a-1/2+6*e
  have hA : 0 ≤ A := by grind
  have hq0 (i) : 0 ≤ q i := by grind
  have hlocal (i) : q i ^ (-(1-a-6*e)) ≤
      (q i ^ (j i-1)) ^ A * q i ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_natCast_mul (hq0 i), ← Real.rpow_add (by grind)]
    apply Real.rpow_le_rpow_of_exponent_le (hq i)
    exact show -(1-a-6*e) ≤ (j i -1 : ℕ)*(a-1/2+6*e)-1/2 by
        have hj := (hj i)
        have hj' : (1 : ℝ) ≤ (j i -1 : ℕ) := by exact_mod_cast show 1 ≤ j i -1 by omega
        nlinarith
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Real.rpow_nonneg (hq0 i) _)
    (fun i _ => hlocal i)
  rw [Finset.prod_mul_distrib, ← prod_rpow_nonneg Finset.univ
    _ (fun i _ => pow_nonneg (hq0 i) _) A] at hprod
  have hD0 : 0 ≤ ∏ i, q i ^ (j i-1) := Finset.prod_nonneg (fun i _ => pow_nonneg (hq0 i) _)
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hN _)
    _ = _ := by
      rw [Real.mul_rpow hN hD0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hN hD0) hdef hA)
      (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hq0 i) _))

section
variable (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P) (u : FreeRow)

lemma original_row_conductor_le :
    (rowCharacter S hS u).modulus.absNorm ≤
      (fixedConductorConstant S : ℝ) * (Ideal.span {u.val} : Ideal O).absNorm := by
  exact_mod_cast by simpa only [fixedConductorConstant, mul_assoc, mul_comm, mul_left_comm]
    using rowCharacter_conductor S hS u

lemma original_row_deletion_radical_le :
    (radical (rowCharacter S hS u).modulus).absNorm ≤
      (fixedConductorConstant S : ℝ) * (Ideal.span {u.val} : Ideal O).absNorm :=
  by
    let χ := rowCharacter S hS u
    have hd : radical χ.modulus ∣ χ.modulus := by
      unfold radical SmoothMobiusCorrection.primeProduct
      rw [SmoothMobiusCorrection.prod_primeSet χ.modulus (fun J => J)]
      exact IdealMobiusDivisorSum.support_product_dvd χ.modulus_ne_bot (Finset.Subset.refl _)
    exact (show ((radical χ.modulus).absNorm : ℝ) ≤ χ.modulus.absNorm by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr
          (Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot)) (map_dvd Ideal.absNorm hd)).trans (original_row_conductor_le S hS u)

theorem row_same_primitive_allocation :
    ∃ ψ : Character, (rowCharacter S hS u).modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      (∀ I : Ideal O, idealCoeff (rowCharacter S hS u) I =
        if IsCoprime I (rowCharacter S hS u).modulus then idealCoeff ψ I else 0) ∧
      ∀ (k : ℕ) (P : Fin k → Ideal O), (∀ i, Prime (P i)) → Function.Injective P →
        ∀ (j : Fin k → ℕ), (∀ i, 2 ≤ j i) →
          (∀ i, P i ^ j i ∣ Ideal.span {u.val}) →
          ∀ a e : ℝ, 51/100 ≤ a → 0 < e →
          ψ.modulus.absNorm ^ (a-1/2+6*e) *
              ∏ i, ((P i).absNorm : ℝ) ^ (-(1-a-6*e)) ≤
            (fixedConductorConstant S * (Ideal.span {u.val} : Ideal O).absNorm) ^
              (a-1/2+6*e) * ∏ i, ((P i).absNorm : ℝ) ^ (-(1/2 : ℝ)) := by
  obtain ⟨ψ, hle, hp, hm, hdef⟩ := show ∃ ψ : Character, (ProbeHighRowFamily.rowCharacter S hS u).modulus ≤ ψ.modulus ∧ FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ (∀ I : Ideal O, idealCoeff (ProbeHighRowFamily.rowCharacter S hS u) I = if IsCoprime I (ProbeHighRowFamily.rowCharacter S hS u).modulus then idealCoeff ψ I else 0) ∧ ∀ (k : ℕ) (P : Fin k → Ideal O), (∀ i, Prime (P i)) → Function.Injective P → ∀ (e : Fin k → ℕ), (∀ i, 2 ≤ e i) → (∀ i, P i ^ e i ∣ Ideal.span {u.val}) → ψ.modulus.absNorm * ∏ i, (P i).absNorm ^ (e i-1) ≤ fixedConductorConstant S * (Ideal.span {u.val} : Ideal O).absNorm by
      obtain ⟨ψ, hle, hp, hn, hm⟩ := show ∃ ψ : Character, (ProbeHighRowFamily.rowCharacter S hS u).modulus ≤ ψ.modulus ∧ FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ ψ.modulus.absNorm ≤ fixedConductorConstant S * (Ideal.span {u.val} : Ideal O).radical.absNorm ∧ ∀ I : Ideal O, idealCoeff (ProbeHighRowFamily.rowCharacter S hS u) I = if IsCoprime I (ProbeHighRowFamily.rowCharacter S hS u).modulus then idealCoeff ψ I else 0 by
          obtain ⟨θ, hn, he⟩ := show ∃ θ : Character, θ.modulus.absNorm ≤ ProbeHighRowFamily.conductorConstant * (Ideal.span {u.val} : Ideal O).radical.absNorm ∧ ∀ n : O, elementCoeff (ProbeHighRowFamily.rawRow u) n = elementCoeff θ n by
              obtain ⟨θ, hn, he⟩ := exists_row_character_radical
                (ProbePhysical.fixedSourcePrincipal ∅ (by simp)) ProbeHighRowFamily.rowMaskElement 1 u.val
                ProbeHighRowFamily.rowMaskElement_ne_zero one_ne_zero u.property.1
                (dvd_mul_left _ _) (dvd_mul_right _ _)
              refine ⟨θ, ?_, ?_⟩
              · simpa [ProbeHighRowFamily.conductorConstant, ProbePhysical.fixedSourcePrincipal,
                  HeckeRayFamily.character, Character.ofResidue] using hn
              · intro n
                have ho := (Classical.choose_spec
                  (OAI.SevenEighths.HeckeRowClosure.exists_row_character_with_conductor (ProbePhysical.fixedSourcePrincipal ∅ (by simp))
                    ProbeHighRowFamily.rowMaskElement 1 u.val ProbeHighRowFamily.rowMaskElement_ne_zero
                    one_ne_zero u.property.1 (dvd_mul_left _ _) (dvd_mul_right _ _))).2 n
                exact ho.trans (he n).symm
          obtain ⟨ψ, hle, hp, hb, hmask⟩ := primitive_of_equal_elements
            (ProbeHighRowFamily.rowCharacter S hS u) (θ.excludePrimes S hS)
            (equal_elements_excludePrimes _ θ he S hS)
          refine ⟨ψ, hle, hp, hb.trans ?_, hmask⟩
          change (θ.modulus * ∏ P ∈ S, P).absNorm ≤ _
          rw [map_mul]
          simpa only [fixedConductorConstant, mul_assoc, mul_comm, mul_left_comm] using
            Nat.mul_le_mul_right ((∏ P ∈ S, P).absNorm) hn
      refine ⟨ψ, hle, hp, hm, ?_⟩
      intro k P hP hdis e he hdiv
      have hb := radical_norm_selected_deficit _
        (Ideal.span_singleton_eq_bot.not.mpr u.property.1) P hP hdis e
        (fun i => (by grind)) hdiv
      calc
        _ ≤ _ := Nat.mul_le_mul_right _ hn
        _ ≤ _ := by nlinarith
  refine ⟨ψ, hle, hp, hm, ?_⟩
  intro k P hP hdis j hj hdiv a e ha he
  apply allocation_of_deficit _ (fun i => by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hP i).ne_zero)) j hj
    _ _ a e (by positivity) ha he
  exact_mod_cast hdef k P hP hdis j hj hdiv

end

lemma actual_multiplicity_divisor (u : FreeRow) (p) (hp : Prime p) :
    (Ideal.span {p} : Ideal O) ^ multiplicity p u.val ∣ Ideal.span {u.val} ∧
      multiplicity p u.val < 6 := by
  refine ⟨⟨Ideal.span {unitPart u p hp}, ?_⟩, multiplicity_lt_six u p hp⟩
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  exact congrArg (fun x => (Ideal.span {x})) (unitPart_spec u p hp).1

variable (e ε : ℝ) (he : 0 < e) (he' : e < 1/1000) (hε : 0 < ε)
include he he' hε

theorem buffered_reflected_right_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (B a : ℝ) (i : ℕ), 2 < B → 51/100 ≤ a → a ≤ 1 →
      detectorMaximum χ (3*(i+1 : ℕ)*B) < a+2*e →
      ∀ (j : ι), (χ j).residue ≠ 1 →
      ∀ w : ℂ, w.re = 1-a-6*e → |w.im| ≤ (3*i+2 : ℕ)*B →
      ‖LFunction (χ j) (1-conj w)‖ ≤
        C * presentationComplexity (χ j) ((3*i+2 : ℕ)*B) ^ ε := by
  obtain ⟨C, hC, hb⟩ := buffered_regular_control e ε he he' hε
  refine ⟨C, hC, ?_⟩
  intro ι _ χ B a i hB ha ha1 hmax j hχ w hw hwi
  have h := hb χ B a i hB ha ha1 hmax j w.im hwi _ (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [show 1-conj w-(2+w.im*I) = ((a+6*e-2 : ℝ) : ℂ) by
          apply Complex.ext
          · simp; linarith
          · simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith)
  rw [HeckeLogarithmicInput.regular_eq_nonprincipal _ hχ] at h
  apply (le_trans (le_add_of_nonneg_right (norm_nonneg _)) h).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by
    unfold presentationComplexity HeckeLogarithmic.complexity; positivity) (by
        unfold presentationComplexity HeckeLogarithmic.complexity
        rw [abs_of_nonneg (show 0 ≤ (3*i+2 : ℕ)*B by positivity)]
        gcongr) hε.le) hC.le

theorem buffered_same_primitive_reflected :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (B a : ℝ) (i : ℕ), 2 < B → 51/100 ≤ a → a ≤ 1 →
      detectorMaximum χ (3*(i+1 : ℕ)*B) < a+2*e →
      ∀ (j : ι) (ψ : Character), FiniteFourier.IsPrimitiveOnIdeals ψ.residue →
      (χ j).residue ≠ 1 →
      (∀ I : Ideal O, idealCoeff (χ j) I =
        if IsCoprime I (χ j).modulus then idealCoeff ψ I else 0) →
      ∀ w : ℂ, w.re = 1-a-6*e → |w.im| ≤ (3*i+2 : ℕ)*B →
      ‖LFunction (χ j) w‖ ≤ C * ψ.modulus.absNorm ^ (a-1/2+6*e) *
        (radical (χ j).modulus).absNorm ^ (6*e+2*ε) *
        (3+(3*i+2 : ℕ)*B)^2 *
        presentationComplexity (χ j) ((3*i+2 : ℕ)*B) ^ ε := by
  obtain ⟨Cg, hCg, hg⟩ := HeckeDyadicReflection.original_reflected_bound
  obtain ⟨Cb, hCb, hb⟩ := buffered_reflected_right_bound e ε he he' hε
  obtain ⟨Cd, hCd, hd⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (χ ψ : Character) (a e : ℝ), 0 < e → 51/100 ≤ a → a ≤ 1 → ∀ w : ℂ, w.re = 1-a-6*e → ‖factors χ.modulus ψ w‖ * ‖(factors χ.modulus ψ (1-conj w))⁻¹‖ ≤ C * ((radical χ.modulus).absNorm : ℝ) ^ (6*e+2*ε) by
      obtain ⟨Cl, hCl, hl⟩ := factors_any_re_subpower_bound ε hε
      obtain ⟨Cr, hCr, hr⟩ := factors_radical_subpower_bound (1/2) ε (by norm_num) hε
      refine ⟨Cl*Cr, mul_pos hCl hCr, ?_⟩
      intro χ ψ a e he ha ha1 w hw
      have hR := HeckeDyadic.radical_norm_ge_one χ.modulus
      calc
        _ ≤ _ :=
          mul_le_mul (show ‖factors χ.modulus ψ w‖ ≤ Cl * (radical χ.modulus).absNorm ^ (6*e+ε) by
              apply (hl χ.modulus ψ w).trans
              apply mul_le_mul_of_nonneg_left _ hCl.le
              apply Real.rpow_le_rpow_of_exponent_le hR
              grind) (by
              exact (le_add_of_nonneg_left (norm_nonneg _)).trans
                (hr χ.modulus ψ _ (by simp; linarith))) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_mul_mul_comm, ← Real.rpow_add (by linarith)]
          congr 2
          ring
  refine ⟨Cg*Cb*Cd, by positivity, ?_⟩
  intro ι _ χ B a i hB ha ha1 hmax j ψ hp hχ hm w hw hwi
  have hr := hg (χ j) ψ hp hχ hm w (by linarith) (by linarith)
  rw [show 1/2-w.re = a-1/2+6*e by
      rw [hw]
      ring] at hr
  have hright := hb χ B a i hB ha ha1 hmax j hχ w hw hwi
  have hdel := hd (χ j) ψ a e he ha ha1 w hw
  have hpc0 : 0 ≤ presentationComplexity (χ j) ((3*i+2 : ℕ)*B) := by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity
  calc
    _ ≤ _ := hr
    _ ≤ Cg * ψ.modulus.absNorm ^ (a-1/2+6*e) * (3+(3*i+2 : ℕ)*B)^2 *
        (Cb * presentationComplexity (χ j) ((3*i+2 : ℕ)*B) ^ ε) *
        (Cd * (radical (χ j).modulus).absNorm ^ (6*e+2*ε)) := by
      gcongr
    _ = _ := by ring

theorem source_calibrated_reflected_allocation :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P)
      (hmaxS : ∀ P ∈ S, P.IsMaximal)
      (_hbad : CanonicalQuadraticSieve.fixedBadPrimes ⊆ S)
      (u : FreeRow), u.val ≠ 1 →
      ∃ ψ : Character, (rowCharacter S hS u).modulus ≤ ψ.modulus ∧
        FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
        (∀ I : Ideal O, idealCoeff (rowCharacter S hS u) I =
          if IsCoprime I (rowCharacter S hS u).modulus then idealCoeff ψ I else 0) ∧
        ((ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val ≠ 0 →
          (rowCharacter S hS u).residue ≠ 1 ∧ ψ.residue ≠ 1) ∧
        ∀ {ι : Type*} [Fintype ι] (η : Character) (twists : ι → Character)
          (B a : ℝ) (i : ℕ), 2 < B → 51/100 ≤ a → a ≤ 1 →
          detectorMaximum (sourceDetectorFamily S hS η u twists) (3*(i+1 : ℕ)*B) < a+2*e →
          ∀ (k : ℕ) (P : Fin k → Ideal O), (∀ j, Prime (P j)) → Function.Injective P →
          ∀ (v : Fin k → ℕ), (∀ j, 2 ≤ v j) →
            (∀ j, P j ^ v j ∣ Ideal.span {u.val}) →
            ∀ w : ℂ, w.re = 1-a-6*e → |w.im| ≤ (3*i+2 : ℕ)*B →
            ‖star ((ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val) *
                HeckeOrigin.continued (rowCharacter S hS u) w‖ *
                ∏ j, ((P j).absNorm : ℝ) ^ (-w.re) ≤
              C * ((fixedConductorConstant S *
                (Ideal.span {u.val} : Ideal O).absNorm) ^ (a-1/2+6*e) *
                ∏ j, ((P j).absNorm : ℝ) ^ (-(1/2 : ℝ))) *
                (radical (rowCharacter S hS u).modulus).absNorm ^ (6*e+2*ε) *
                (3+(3*i+2 : ℕ)*B)^2 *
                presentationComplexity (rowCharacter S hS u) ((3*i+2 : ℕ)*B) ^ ε := by
  obtain ⟨C, hC, hb⟩ := buffered_same_primitive_reflected e ε he he' hε
  refine ⟨C, hC, ?_⟩
  intro S hS hmaxS hbad u hu
  obtain ⟨ψ, hle, hp, hm, hall⟩ := row_same_primitive_allocation S hS u
  have hactive (hc : (ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val ≠ 0) :
      (rowCharacter S hS u).residue ≠ 1 ∧ ψ.residue ≠ 1 := by
    have hn := calibrated_row_nonprincipal S hS hmaxS hbad u hu hc
    exact ⟨hn, fun h => hn ((principal_iff_of_mask _ ψ hm).mpr h)⟩
  refine ⟨ψ, hle, hp, hm, hactive, ?_⟩
  intro ι _ η twists B a i hB ha ha1 hbin k P hP hdis v hv hdiv w hw hwi
  have hpc0 : 0 ≤ presentationComplexity (rowCharacter S hS u) ((3*i+2 : ℕ)*B) := by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity
  by_cases hc : (ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val = 0
  · simp only [hc, star_zero, zero_mul, norm_zero]
    positivity
  · have hn := (hactive hc).1
    have hL := hb _ B a i hB ha ha1 hbin
      (Sum.inl true) ψ hp hn hm w hw hwi
    simp only [sourceDetectorFamily_numerator] at hL
    have hal := hall k P hP hdis v hv hdiv a e ha he
    rw [← hw] at hal
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ((show ‖star ((ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val) * HeckeOrigin.continued (rowCharacter S hS u) w‖ ≤ ‖LFunction (rowCharacter S hS u) w‖ by
            rw [HeckeOrigin.continued, ite_eq_right hn, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (by
                rw [norm_star]
                exact (ProbePhysical.calibrationForSet S hmaxS).residueMonoid_norm_le_one _)).trans hL) (by positivity)
      _ = C * (radical (rowCharacter S hS u).modulus).absNorm ^ (6*e+2*ε) *
          (3+(3*i+2 : ℕ)*B)^2 *
          presentationComplexity (rowCharacter S hS u) ((3*i+2 : ℕ)*B) ^ ε *
          (ψ.modulus.absNorm ^ (a-1/2+6*e) *
          ∏ j, ((P j).absNorm : ℝ) ^ (-w.re)) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hal (by positivity)
      _ = _ := by ring
