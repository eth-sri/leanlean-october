module

public import OAI.NumberTheory.DirichletL.PrimeRows.Continuation

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalQuadraticSieve CompletedGauss

local notation "O" => HeckeFamily.O

def ramifiedIndices (S : Finset (Ideal O)) (u : FreeRow) : Finset {P : PrimeIdeal // P.val∉S} :=
  (SmoothMobiusCorrection.primeSet (Ideal.span {u.val})).subtype (fun P => P.val∉S)

theorem mem_ramifiedIndices (S : Finset (Ideal O)) (u : FreeRow)
    (P : {P : PrimeIdeal // P.val∉S}) : P∈ramifiedIndices S u ↔ P.val.val∣Ideal.span {u.val} := by
  simp only [ramifiedIndices,Finset.mem_subtype,SmoothMobiusCorrection.mem_primeSet,
    IdealMobiusDivisorSum.primeSupport,Multiset.mem_toFinset,
    UniqueFactorizationMonoid.mem_normalizedFactors_iff
      (Ideal.span_singleton_eq_bot.not.mpr u.property.1),
    P.val.property,true_and]

def ramifiedFactor (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (η : Character) (u : FreeRow) (P : {P : PrimeIdeal // P.val∉S}) (x w z : ℂ) : ℂ :=
  if P.val.val∣Ideal.span {u.val} then
    ramifiedCorrection η u P.val (outside_prime_supported S hS.bad P.val P.property) x w z else 1

theorem ramifiedFactor_hasProd (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (η) (u) (x w z) :
    HasProd (fun P =>ramifiedFactor S hS η u P x w z) (ramifiedProduct S hS η u x w z) := by
  rw [←show ∏ P∈ramifiedIndices S u,ramifiedFactor S hS η u P x w z = ramifiedProduct S hS η u x w z by
      unfold ramifiedProduct
      apply Finset.prod_bij (fun P hP =>
        (⟨P.val,Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hP,P.property⟩⟩))
      · simp
      · grind
      · intro P hP
        refine ⟨⟨P.val,(Finset.mem_filter.mp P.property).2⟩, Finset.mem_subtype.mpr (Finset.mem_filter.mp P.property).1,?_⟩
        · rfl
      · intro P hP
        simp only [ramifiedFactor,ite_eq_left ((mem_ramifiedIndices S u P).mp hP)]]
  apply hasProd_prod_of_ne_finset_one
  intro P hP
  exact ite_eq_right (fun hd => hP ((mem_ramifiedIndices S u P).mpr hd))

theorem supported_prime_coprime (P : PrimeIdeal) (hs : Supported P.val) (u : O)
    (hn : ¬P.val∣Ideal.span {u}) : IsCoprime P.val (Ideal.span {u}) := by
  let p := primaryGenerator P.val
  have he := span_primaryGenerator_of_supported P.val hs
  rw [←he,Ideal.isCoprime_span_singleton_iff]
  exact (supported_primeGenerator_prime P hs).irreducible.coprime_iff_not_dvd.mpr (by
      intro hd
      apply hn
      rwa [Ideal.dvd_iff_le,←he,Ideal.span_singleton_le_span_singleton])

theorem continuedCorrection_eq_initial (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (η) (u) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    continuedCorrection S hS η u x w z=globalCorrection S η u x w z := by
  have he := (ramifiedFactor_hasProd S hS η u x w z).mul ((show Multipliable (fun P : {P : PrimeIdeal // P.val∉S} =>unramifiedFactor η u P.val x w z) by
      have hS := hS.tail
      let F := fun P : {P : PrimeIdeal // P.val∉S} => unramifiedFactor η u P.val x w z
      let B := fun P : {P : PrimeIdeal // P.val∉S} => globalPrimeDefectBound P.val
      have hB (P) : ‖F P-1‖≤B P :=
        show ‖unramifiedFactor η u P.val x w z-1‖≤globalPrimeDefectBound P.val by
            unfold unramifiedFactor
            split_ifs
            · simpa using globalPrimeDefectBound_nonneg P.val
            · apply OAI.SevenEighths.ProbeEuler.unramifiedClosed_open_region_bound
              · exact_mod_cast hS.norm_four P.val P.property
              · exact OAI.SevenEighths.ProbeEuler.actualAPhase_norm_le_one η _
              · exact idealCoeff_norm_le_one η _
              · exact OAI.CanonicalRowCompletion.idealRowHom_norm u.val _
              · exact by linarith
              · exact by linarith
              · exact by linarith
      refine ⟨Complex.exp (∑' P,Complex.log (F P)),?_⟩
      apply ((OAI.SevenEighths.ProbeEuler.log_summable_of_defect F B hS.summable hB hS.half).of_norm.hasSum.cexp).congr
      intro T
      apply Finset.prod_congr rfl
      intro P hP
      exact Complex.exp_log (OAI.SevenEighths.ProbeEuler.factor_ne_zero_of_defect _ ((hB P).trans (hS.half P)))).hasProd)
  have hlocal (P : {P : PrimeIdeal // P.val∉S}) :
      ramifiedFactor S hS η u P x w z*unramifiedFactor η u P.val x w z=
        localCorrection η u P.val x w z := by
    have hs := outside_prime_supported S hS.bad P.val P.property
    by_cases h : P.val.val∣Ideal.span {u.val}
    · simp only [ramifiedFactor,unramifiedFactor,ite_eq_left h,mul_one]
      exact (localCorrection_eq_ramified η u P.val hs h x w z hx hw hz).symm
    · simp only [ramifiedFactor,unramifiedFactor,ite_eq_right h,one_mul]
      exact (localCorrection_unramified_ideal η u P.val hs
        (supported_prime_coprime P.val hs u.val h) x w z hx hw hz).symm
  exact (show HasProd (fun P : {P : PrimeIdeal // P.val∉S} =>localCorrection η u P.val x w z) (continuedCorrection S hS η u x w z) by simpa only [hlocal,continuedCorrection,unramifiedProduct] using he).tprod_eq.symm
